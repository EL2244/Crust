import Common.Threshold.Proof.Rounds.FrostWorld
import Common.Tools.Calls
/-! # Sessions of the FROST-shaped coordinator beside any cheaters -/
noncomputable section
namespace Common.Threshold.Rounds.Frost
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {place : ℕ → ℕ}
variable {g : Hash F G N → F} {K : Coordinator (scheme Φ place)} {s : ℕ} {M : Model (scheme Φ place)}
  {t : Task (types F G N)} {l : List (Record (scheme Φ place))}

/-- All frames so far. -/
abbrev past (l : List (Record (scheme Φ place))) (z : Place (scheme Φ place)) := z.2.1.flatten ++ l.flatMap (·.frames)
/-- The book counts the runs that were asked for, and each of its tokens was heard in the run before the next. -/
structure Booked (s : ℕ) (k : Book G N) (fs : List (Frame (scheme Φ place))) : Prop where
  runs : ∀ f ∈ fs, ∃ j < k.count f.card, f.input.1 = Nat.pair s j
  token : ∀ c x, k.token c = some x → ∃ f ∈ fs, f.card = c ∧ next f.input.1 = Nat.pair s (k.count c) ∧ ∃ z, f.heard = some (z, x)
/-- The requests of a round. -/
abbrev asks (Φ : Setting F G N) (place : ℕ → ℕ) (s : ℕ) (P : Finset (Fin N)) (y : Command (types F G N)) (k : Book G N) :
    Fin N → Option (Input (scheme Φ place)) := fun c => if c ∈ P then some (Nat.pair s (k.count c), .inl y) else none
/-- The book after a round. -/
abbrev booked (P : Finset (Fin N)) (k : Book G N) (o : Fin N → Option (Option F × (G × G))) : Book G N :=
  ⟨fun c => if c ∈ P then k.count c + 1 else k.count c, fun c => if c ∈ P then (o c).map (·.2) else k.token c⟩
theorem sent_asks (hK : ∀ run, K.link run = run.unpair.1) {P y k rs} (sub : P ⊆ t.parties) (cov : t.Covers y)
    (b : Booked s k (rs.flatten ++ l.flatMap (·.frames))) : sent K s t l (asks Φ place s P y k) rs = asks Φ place s P y k := by
  funext c
  by_cases h : c ∈ P
  · have e : asks Φ place s P y k c = some (Nat.pair s (k.count c), .inl y) := if_pos h
    rw [e]
    refine sent_some.2 ⟨e, sub h, by simp [hK], fun y' q => ⟨by cases q; exact cov, fun f hf a r => ?_⟩⟩
    obtain ⟨j, lt, e⟩ := b.runs f hf
    rw [a] at lt; rw [e] at r
    simp only [Nat.pair_eq_pair, true_and] at r
    omega
  · simp [sent, asks, h]
variable (g K s M l) in
/-- What a round with the command `y` to the parties `P` leaves. -/
structure Rounded (P : Finset (Fin N)) (y : Command (types F G N)) (k : Book G N) (z : Place (scheme Φ place))
    (o : Fin N → Option (Option F × (G × G))) (z' : Place (scheme Φ place)) : Prop where
  settled : Settled K s (past l z') z'.1 z'.2.2
  book : Booked s (booked P k o) (past l z')
  grows : ∀ f ∈ z.2.1.flatten, f ∈ z'.2.1.flatten
  frame : ∀ c ∈ P, ∃ st, (⟨c, (Nat.pair s (k.count c), .inl y), st, o c⟩ : Frame (scheme Φ place)) ∈ z'.2.1.flatten ∧
    (st = some none → z'.2.2.log.Corrupt c)
  len : z'.2.1.length = z.2.1.length + 1
  fresh : ∀ c ∈ P, ∀ x, ¬ z.2.2.log.Started c (Nat.pair s (k.count c)) x
  plays : ∃ u u', Plays (S := scheme Φ place) g K s M (u, z.2.2) (u', z'.2.2)
theorem rounded (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x) {P y k} {z : Place (scheme Φ place)} (sub : P ⊆ t.parties) (cov : t.Covers y)
    (set : Settled K s (past l z) z.1 z.2.2) (b : Booked s k (past l z)) {u c said}
    (p : Plays (S := scheme Φ place) g K s M (opened K s t l (asks Φ place s P y k) z.2.1 z.1, z.2.2) (u, c)) :
    Rounded g K s M l P y k z (heard K s t l (asks Φ place s P y k) z.2.1 u said) (after K s t l (asks Φ place s P y k) z.2.1 u said c) := by
  have snt := sent_asks hK sub cov b
  have at_ : ∀ d ∈ P, sent K s t l (asks Φ place s P y k) z.2.1 d = some (Nat.pair s (k.count d), .inl y) := fun d h => by
    rw [snt]; exact if_pos h
  have old : ∀ f ∈ past l z, f ∈ past l (after K s t l (asks Φ place s P y k) z.2.1 u said c) := fun f h => by
    simp only [past, after, List.flatten_cons, List.append_assoc]; exact List.mem_append_right _ h
  have frame : ∀ d ∈ P, ∃ st, (⟨d, (Nat.pair s (k.count d), .inl y), st, heard K s t l (asks Φ place s P y k) z.2.1 u said d⟩ :
      Frame (scheme Φ place)) ∈ (after K s t l (asks Φ place s P y k) z.2.1 u said c).2.1.flatten ∧
      (st = some none → c.log.Corrupt d) := fun d h => by
    obtain ⟨st, q, e, m⟩ := frame_of_sent (said := said) (at_ d h) p
    refine ⟨st, by rw [e]; simp only [after, List.flatten_cons]; exact List.mem_append_left _ m, fun v => ?_⟩
    exact party_iff.1 (p.refused free (by simp [hK]) (opened_sent (at_ d h))
      (fun i hi _ t' => by obtain rfl : i = d := hi; exact set.fresh (i := i) (sent_some.1 (at_ i h)).2 t') (v ▸ q))
  refine ⟨set.round p, ⟨fun f hf => ?_, fun d x e => ?_⟩, fun f h => ?_, frame, rfl, fun d h x => ?_, _, _, p⟩
  · have up : ∀ f' ∈ past l z, f'.card = f.card → f'.input = f.input →
        ∃ j < (booked P k (heard K s t l (asks Φ place s P y k) z.2.1 u said)).count f.card, f.input.1 = Nat.pair s j := by
      intro f' h a e
      obtain ⟨j, lt, q⟩ := b.runs f' h
      exact ⟨j, by rw [a] at lt; dsimp only; split_ifs <;> omega, e ▸ q⟩
    simp only [past, after, List.flatten_cons, List.append_assoc] at hf
    rcases List.mem_append.1 hf with hf | hf
    · rcases set.new_frame p hf with q | ⟨-, f', h, a, e⟩
      · rw [snt] at q
        unfold asks at q
        split_ifs at q with h
        exact ⟨k.count f.card, by simp [h], by rw [← Option.some.inj q]⟩
      · exact up f' h a e
    · exact up f hf rfl rfl
  · dsimp only at e ⊢
    split_ifs at e ⊢ with h
    · obtain ⟨st, m, -⟩ := frame d h
      obtain ⟨⟨v, x'⟩, a, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨_, List.mem_append_left _ m, rfl, next_pair _ _, v, a⟩
    · obtain ⟨f, hf, q⟩ := b.token d x e
      exact ⟨f, old f hf, q⟩
  · simp only [after, List.flatten_cons]; exact List.mem_append_right _ h
  · exact set.fresh (i := d) (sent_some.1 (at_ d h)).2 x
theorem leads_round (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x) {P y k} {z : Place (scheme Φ place)} (sub : P ⊆ t.parties) (cov : t.Covers y)
    (set : Settled K s (past l z) z.1 z.2.2) (b : Booked s k (past l z)) :
    Leads (S := scheme Φ place) g K s M t l (round s P y k) z fun x z' => x.2 = booked P k x.1 ∧ Rounded g K s M l P y k z x.1 z' :=
  fun _ _ _ p => ⟨rfl, rounded hK free sub cov set b p⟩
/-- The party gave no reply in a round, and it was late or is corrupt. -/
def Mute (fs : List (Frame (scheme Φ place))) (w : Log (scheme Φ place)) (c : Fin N) : Prop :=
  ∃ f ∈ fs, f.card = c ∧ f.heard = none ∧ (f.Kept → w.Corrupt c)
variable (g K s M l) in
/-- What the gathering of tokens leaves. A party with no token gave no reply. -/
structure Gathered (P : Finset (Fin N)) (z : Place (scheme Φ place)) (k : Book G N) (z' : Place (scheme Φ place)) : Prop where
  settled : Settled K s (past l z') z'.1 z'.2.2
  book : Booked s k (past l z')
  mute : ∀ c ∈ P, k.token c = none → Mute z'.2.1.flatten z'.2.2.log c
  plays : ∃ u u', Plays (S := scheme Φ place) g K s M (u, z.2.2) (u', z'.2.2)
theorem leads_gather (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x) {P k} {z : Place (scheme Φ place)} (sub : P ⊆ t.parties)
    (set : Settled K s (past l z) z.1 z.2.2) (b : Booked s k (past l z)) :
    Leads (S := scheme Φ place) g K s M t l (gather s P k) z fun k' z' => Gathered g K s M l P z k' z' ∧
      ((∀ c ∈ P, k.token c ≠ none) → z'.2.1 = z.2.1) := by
  unfold gather
  dsimp only
  split_ifs with h
  · exact ⟨⟨set, b, fun c hc e => absurd (mem_filter.2 ⟨hc, e⟩) (h ▸ Finset.notMem_empty c), z.1, z.1, .refl⟩, fun _ => rfl⟩
  · rw [Pg.map_eq, leads_bind]
    refine (leads_round hK free ((filter_subset _ _).trans sub) (by cases t <;> trivial) set b).mono fun x z' ⟨e, r⟩ => ?_
    refine ⟨⟨r.settled, e ▸ r.book, fun c hc q => ?_, r.plays⟩, fun a => absurd (filter_eq_empty_iff.2 a) h⟩
    rw [e] at q
    dsimp only at q
    split_ifs at q with m
    · obtain ⟨st, m, v⟩ := r.frame c m
      have n := Option.map_eq_none_iff.1 q
      exact ⟨_, m, rfl, n, fun kept => v ((kept_none n).1 kept)⟩
    · exact absurd (mem_filter.2 ⟨hc, q⟩) m
end Common.Threshold.Rounds.Frost

namespace Common.Threshold.Rounds.Frost
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N}
variable {g : Hash F G N → F} {s : ℕ} {t : Task (types F G N)}

section Judge
variable {place : ℕ → ℕ}
variable (g) in
/-- The ground on which a judge convicts: a share that fails, or no share for a request that echoed the party's token. -/
def Guilty (pub : G × (Fin N → G)) (es : List (Exhibit (scheme Φ place))) (c : Fin N) : Prop :=
  ∃ run r o, (c, (run, .inl (.sign r)), o) ∈ es ∧ r.share = Φ.holding pub.1 ∧ c ∈ r.signers ∧
    o.1.elim (∃ e ∈ es, e.1 = c ∧ next e.2.1.1 = run ∧ e.2.2.2 = r.aux c) (¬ Φ.Passes r (chal g r) c (pub.2 c) ·)
theorem convicts_iff {pub es out} (h : out ∈ (fixed (V := fun _ => F) g ((court Φ place).convicts pub t es)).support) {X} :
    X ∈ out ↔ ∃ c ∈ t.parties, X = {c} ∧ Guilty g pub es c := by
  simp only [court] at h
  rw [fixed_map, PMF.mem_support_map_iff] at h
  obtain ⟨vs, hv, rfl⟩ := h
  have all := support_mapM _ _ _ _ hv
  rw [List.reduceOption_mem_iff]
  constructor
  · intro m
    obtain ⟨⟨d, ⟨run, x⟩, o⟩, he, q⟩ := forall₂_right all m
    rcases x with (_ | _ | r | _ | _) | x <;> first | exact x.elim | (simp at q; done) | skip
    dsimp only at q
    rw [fixed_map, fixed_challenge, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at q
    split_ifs at q with a
    exact ⟨d, a.1, Option.some.inj q, run, r, o, he, a.2⟩
  · rintro ⟨c, hc, rfl, run, r, o, he, a⟩
    obtain ⟨v, m, q⟩ := forall₂_left all he
    dsimp only at q
    rw [fixed_map, fixed_challenge, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, if_pos ⟨hc, a⟩] at q
    exact q ▸ m
theorem mem_silent {P : Finset (Fin N)} {f : Finding (types F G N)} : f ∈ silent P ↔ ∃ c ∈ P, f = ⟨{c}, true⟩ := by
  simp [silent, eq_comm]
theorem mem_guilty {P : Finset (Fin N)} {f : Finding (types F G N)} : f ∈ guilty P ↔ ∃ c ∈ P, f = ⟨{c}, false⟩ := by
  simp [guilty, eq_comm]
theorem silent_nil {P : Finset (Fin N)} : (silent P : List (Finding (types F G N))) = [] ↔ P = ∅ := by simp [silent]
theorem guilty_nil {P : Finset (Fin N)} : (guilty P : List (Finding (types F G N))) = [] ↔ P = ∅ := by simp [guilty]
omit [Field F] [AddCommGroup G] [Module F G] in
theorem parties_sign {h P m} : (Task.sign (τ := types F G N) h P m).parties = P := by simp [Task.parties, Task.old, Task.new]
omit [Field F] [AddCommGroup G] [Module F G] in
theorem parties_prepare {h P} : (Task.prepare (τ := types F G N) h P).parties = P := by simp [Task.parties, Task.old, Task.new]
end Judge
variable {M : Model (scheme Φ)} {l : List (Record (scheme Φ))}

/-- What the coordinator has heard. -/
abbrev exhibits (fs : List (Frame (scheme Φ))) : List (Exhibit (scheme Φ)) :=
  fs.filterMap fun f => f.heard.map fun o => (f.card, f.input, o)
theorem mem_exhibits {fs : List (Frame (scheme Φ))} {f} (h : f ∈ fs) {o} (e : f.heard = some o) : (f.card, f.input, o) ∈ exhibits fs :=
  List.mem_filterMap.2 ⟨f, h, by simp [e]⟩
variable (g s t l) in
/-- How a session ends. Each finding names one party of the task, which gave no reply, or is asked about a holding that
was not dealt, or is guilty on what was heard and is no honest party on authentic links. With no finding, a signing session
on enough parties gives a valid signature. -/
structure Ends (p : Polynomial F) (k₀ : Book G N) (v : Verdict (types F G N)) (k : Book G N) (z : Place (scheme Φ)) : Prop where
  regular : Regular Φ g p z.2.2
  settled : Settled (coordinator Φ) s (past l z) z.1 z.2.2
  book : Booked s k (past l z)
  keyless : v.key = none
  found : ∀ f ∈ v.found, ∃ c ∈ t.parties, f.who = {c} ∧ (f.silence ∧ Mute z.2.1.flatten z.2.2.log c ∨
    f.silence ∧ (∃ h P m, t = .sign h P m ∧ h ≠ Φ.holding (pubOf Φ p).1) ∨
    Guilty g (pubOf Φ p) (exhibits (past l z)) c ∧ ¬ ∀ f' ∈ past l z, f'.card = c → f'.Kept ∨ f'.heard = none)
  signs : ∀ h P m, t = .sign h P m → h.com.T ≤ #P → 0 < h.com.T → v.found = [] →
    ∃ x ∈ v.sig, x.2 • Φ.b = x.1 + g (.inr (x.1, h.key, m)) • h.key
  quick : (∀ c ∈ t.parties, k₀.token c ≠ none) → z.2.1.length ≤ 1
  ready : ∀ h P, t = .prepare h P → ∀ c ∈ P, k.token c = none → Mute z.2.1.flatten z.2.2.log c
theorem Gathered.ends {p P k₀ k u} {c : Config (scheme Φ)} {z' : Place (scheme Φ)} (h : Gathered g (coordinator Φ) s M l P (u, [], c) k z')
    (same : (∀ c ∈ P, k₀.token c ≠ none) → z'.2.1 = []) (reg : Regular Φ g p c) (eq : t.parties = P)
    (no : ∀ h P' m, t = .sign h P' m → ∃ c ∈ P, k.token c = none) :
    Ends g s t l p k₀ { found := silent {c ∈ P | k.token c = none} } k z' := by
  obtain ⟨u, u', pl⟩ := h.plays
  refine ⟨Regular.plays (a := (u, _)) reg pl, h.settled, h.book, rfl, fun f hf => ?_, fun h' P' m e _ _ q => ?_,
    fun a => by simp [same (eq ▸ a)], fun h' P' e c hc => h.mute c (by rw [← eq, e, parties_prepare]; exact hc)⟩
  · obtain ⟨c, hc, rfl⟩ := mem_silent.1 hf
    obtain ⟨a, b⟩ := mem_filter.1 hc
    exact ⟨c, eq ▸ a, rfl, .inl ⟨rfl, h.mute c a b⟩⟩
  · obtain ⟨c, a, b⟩ := no h' P' m e
    exact absurd (mem_filter.2 ⟨a, b⟩) (silent_nil.1 q ▸ Finset.notMem_empty c)
theorem leads_session (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) {p k u} {c : Config (scheme Φ)}
    (reg : Regular Φ g p c) (set : Settled (coordinator Φ) s (l.flatMap (·.frames)) u c) (b : Booked s k (l.flatMap (·.frames))) :
    Leads (S := scheme Φ) g (coordinator Φ) s M t l ((coordinator Φ).lead c.log.pub s t k) (u, [], c)
      fun x z => Ends g s t l p k x.1 x.2 z := by
  have hK : ∀ run, (coordinator Φ).link run = run.unpair.1 := fun _ => rfl
  cases t with
  | prepare h P =>
    dsimp only
    rw [Pg.map_eq, leads_bind]
    exact (leads_gather hK free (z := (u, [], c)) parties_prepare.ge set b).mono fun k z q => q.1.ends q.2 reg parties_prepare nofun
  | sign h P m =>
    have sub : P ⊆ (Task.sign h P m).parties := parties_sign.ge
    dsimp only
    split_ifs with bad small
    · refine ⟨reg, set, b, rfl, fun f hf => ?_, fun h' P' m' e a pos q => ?_, fun _ => by simp, nofun⟩
      · obtain ⟨d, hd, rfl⟩ := mem_silent.1 hf
        exact ⟨d, sub hd, rfl, .inr (.inl ⟨rfl, h, P, m, rfl, reg.pub ▸ bad⟩)⟩
      · cases e
        rw [silent_nil.1 q] at a
        simp at a; omega
    · refine ⟨reg, set, b, rfl, nofun, fun h' P' m' e a _ _ => ?_, fun _ => by simp, nofun⟩
      cases e
      rw [not_not.1 bad] at a
      exact absurd small (not_lt.2 a)
    obtain rfl : h = Φ.holding (pubOf Φ p).1 := by rw [← reg.pub]; exact not_not.1 bad
    have big := not_lt.1 small
    rw [leads_bind]
    refine (leads_gather hK free (z := (u, [], c)) sub set b).mono fun k' z ⟨q, same⟩ => ?_
    split_ifs with miss
    · exact q.ends same reg parties_sign fun _ _ _ _ => miss
    obtain ⟨u₁, u₂, pl⟩ := q.plays
    have reg₁ : Regular Φ g p z.2.2 := Regular.plays (a := (u₁, _)) reg pl
    set r : Request (types F G N) := ⟨Φ.holding (pubOf Φ p).1, P, m, fun c => (k'.token c).getD 0⟩ with hr
    rw [leads_bind]
    refine (leads_round hK free sub (y := .sign r) ⟨rfl, rfl, subset_univ _⟩ q.settled q.book).mono fun ⟨o, k''⟩ z' ⟨e, w⟩ => ?_
    dsimp only at e w ⊢
    rw [leads_bind, hashing, leads_via, fixed_challenge]
    intro x hx
    obtain rfl : x = chal g r := by simpa using hx
    obtain ⟨u₃, u₄, pl'⟩ := w.plays
    have reg₂ : Regular Φ g p z'.2.2 := Regular.plays (a := (u₃, _)) reg₁ pl'
    have old : ∀ f ∈ past l z, f ∈ past l z' := fun f h =>
      (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (w.grows f h)) (List.mem_append_right _)
    have logged : ∀ f ∈ past l z', ∀ y, f.heard = some y → (f.Kept ∨ f.heard = none) →
        ∃ n, .step f.card f.input.1 f.input.2 y n ∈ z'.2.2.log.events := fun f hf y e a => by
      obtain ⟨n, a⟩ := (kept_some e).1 (a.resolve_right (by simp [e]))
      exact ⟨n, party_iff.1 (w.settled.1.frames f hf _ a)⟩
    rw [reg.pub]
    refine ⟨reg₂, w.settled, e ▸ w.book, rfl, fun f hf => ?_, fun h' P' m' e' _ _ nil => ?_,
      fun a => by rw [w.len, same fun c hc => a c (sub hc)]; rfl, nofun⟩
    · rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨d, hd, rfl⟩ := mem_silent.1 hf
        obtain ⟨hd, none'⟩ := mem_filter.1 hd
        obtain ⟨st, fr, ref⟩ := w.frame d hd
        refine ⟨d, sub hd, rfl, ?_⟩
        cases ho : o d with
        | none => exact .inl ⟨rfl, _, fr, rfl, ho, fun kept => ref ((kept_none ho).1 kept)⟩
        | some y =>
          obtain ⟨v, x⟩ := y
          obtain rfl : v = none := by simpa [ho] using none'
          obtain ⟨tok, ht⟩ := Option.ne_none_iff_exists'.1 fun q => miss ⟨d, hd, q⟩
          obtain ⟨f₀, m₀, a₀, n₀, z₀, h₀⟩ := q.book.token d tok ht
          have aux : tok = r.aux d := by simp [hr, ht]
          refine .inr (.inr ⟨⟨_, r, (none, x), mem_exhibits (List.mem_append_left _ fr) ho, rfl, hd, _,
            mem_exhibits (old _ m₀) h₀, a₀, n₀, aux⟩, fun auth => ?_⟩)
          obtain ⟨n, ev⟩ := logged _ (List.mem_append_left _ fr) _ ho (auth _ (List.mem_append_left _ fr) rfl)
          obtain ⟨y₀, s₀⟩ := (kept_some h₀).1 ((auth _ (old _ m₀) a₀).resolve_right (by simp [h₀]))
          have ev₀ := party_iff.1 (q.settled.1.frames f₀ m₀ _ s₀)
          rw [a₀] at ev₀
          have fresh := w.fresh d hd
          rw [← n₀] at fresh
          dsimp only at ev
          rw [← n₀] at ev
          have := reg₂.fine.answers pl'.suffix ev₀ (by rw [show z'.2.2.log.pub = z.2.2.log.pub from pl'.pub]; exact fresh) ev
            (by rw [reg₂.pub]) hd aux
          cases this
      · obtain ⟨d, hd, rfl⟩ := mem_guilty.1 hf
        obtain ⟨hd, v, hv, fails⟩ := mem_filter.1 hd
        obtain ⟨st, fr, -⟩ := w.frame d hd
        obtain ⟨⟨v', x⟩, ho, (rfl : v' = some v)⟩ := Option.bind_eq_some_iff.1 hv
        refine ⟨d, sub hd, rfl, .inr (.inr ⟨⟨_, r, (some v, x), mem_exhibits (List.mem_append_left _ fr) ho, rfl, hd, fails⟩,
          fun auth => ?_⟩)⟩
        obtain ⟨n, ev⟩ := logged _ (List.mem_append_left _ fr) _ ho (auth _ (List.mem_append_left _ fr) rfl)
        obtain ⟨r', e₁, -, -, ok⟩ := reg₂.fine.passes ev rfl
        cases e₁
        exact fails (reg₂.pub ▸ ok)
    · cases e'
      obtain ⟨n₁, n₂⟩ := List.append_eq_nil_iff.1 nil
      refine ⟨_, rfl, shares_add (r := r) reg.low big _ fun d hd => ?_⟩
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 fun q => Finset.notMem_empty d (silent_nil.1 n₁ ▸ mem_filter.2 ⟨hd, q⟩)
      rw [hv]
      exact not_not.1 fun q => Finset.notMem_empty d (guilty_nil.1 n₂ ▸ mem_filter.2 ⟨hd, v, hv, q⟩)
  | _ => exact ⟨reg, set, b, rfl, nofun, nofun, fun _ => by simp, nofun⟩

/-- On authentic links each finding stands. -/
theorem Ends.stands {p k₀ v k z} (h : Ends g s t l p k₀ v k z) (keyless : ∀ q ∈ l, q.verdict.key = none)
    (links : Authentic z.2.2.log (closing t l v z)) : ∀ f ∈ v.found, (coordinator Φ).Stands s z.2.2.log ⟨t, z.2.1, v⟩ l 1 f := by
  intro f hf
  obtain ⟨c, hc, e, q⟩ := h.found f hf
  refine ⟨by simpa [e] using hc, by simp [e], c, by simp [e], or_iff_not_imp_left.2 fun cl => ?_⟩
  rw [not_not] at cl
  rcases q with ⟨a, f', m, b, -, n⟩ | ⟨a, x, P, m, rfl, ne⟩ | ⟨-, q⟩
  · exact ⟨a, fun rd => rd.2 (.inl ⟨f', m, b, fun kept => clean_iff.1 cl (n kept)⟩)⟩
  · refine ⟨a, fun ⟨able, _⟩ => ne ?_⟩
    have := (holds_iff keyless).1 (able.2.1 (x, P) rfl (parties_sign.le hc))
    rwa [h.regular.pub] at this
  · exact absurd (fun f' m (a : f'.card = c) => links f' m (a ▸ cl)) q
/-- A session that is due, on enough parties and with no finding, is done. -/
theorem Ends.done {rule p k₀ v k z} (h : Ends g s t l p k₀ v k z) (safe : t.Safe (model Φ id rule) z.2.2.log)
    (due : (coordinator Φ).Due z.2.2.log.pub t) (has : t.Has {}) (nil : v.found = []) :
    ∀ d ∈ (fixed (V := fun _ => F) g ((coordinator Φ).done s (model Φ id rule) z.2.2.log ⟨t, z.2.1, v⟩ l)).support, d := by
  intro d hd
  cases t with
  | prepare => simpa [Coordinator.done] using hd
  | sign x P m =>
    obtain ⟨y, hy, ok⟩ := h.signs x P m rfl (by simpa using has.1 (x, P) rfl) (Nat.zero_lt_of_lt (safe.2.2 (x, P) rfl).1.1) nil
    simp only [Coordinator.done, Option.mem_def.1 hy, Option.elim, Pg.map_eq, call_bind, fixed_ask, fixed_ret, PMF.support_pure,
      Set.mem_singleton_iff] at hd
    exact hd ▸ ok
  | _ => exact due.2.2.elim
/-- After a preparation, a party with no token missed a round or is corrupt. -/
def Primed (k : Book G N) (l : List (Record (scheme Φ))) (w : Log (scheme Φ)) : Prop :=
  ∀ q ∈ l.head?, ∀ h P, q.task = .prepare h P → ∀ c ∈ P, k.token c = none → Mute q.frames w c
/-- A goal that no end of a session wins has chance 0. -/
theorem adv_zero (B : Cheaters (scheme Φ)) (free : ∀ w i run x, run.unpair.1 = B.name → M.allows w i run x) (C n)
    (P : ℕ → _ → _ → _ → Prop → Prog (Hash F G N) (fun _ => F) Prop)
    (h : ∀ g t l p k₀ v k z, Ends g B.name t l p k₀ v k z → (∀ q ∈ l, q.verdict.key = none) → Primed k₀ l z.2.2.log →
      fixed (V := fun _ => F) g ((coordinator Φ).goal B.name M (P B.name) (closing t l v z) z.2.2) True = 0) :
    FixedAndRandom fun E => (coordinator Φ).adv B M E C n (fun s => (coordinator Φ).goal s M (P s)) = 0 := by
  have grow : ∀ {k l} {c c' : Config (scheme Φ)}, c.log.events <:+ c'.log.events → Primed k l c.log → Primed k l c'.log :=
    fun suf a q hq h P e c hc n => (a q hq h P e c hc n).imp fun _ ⟨a, b, d, e⟩ => ⟨a, b, d, fun kept => suf.subset (e kept)⟩
  refine (fixedAndRandom_le _ (ε := 0) fun g => ?_).imp fun E q => le_antisymm q (Env.pr_nonneg _ _)
  refine adv_le (g := g) B C n P ENNReal.zero_ne_top (fun k u l c => (∃ p, Regular Φ g p c) ∧
    Settled (coordinator Φ) B.name (l.flatMap (·.frames)) u c ∧ Booked B.name k (l.flatMap (·.frames)) ∧
      (∀ q ∈ l, q.verdict.key = none) ∧ Primed k l c.log)
    (fun r hr => ⟨Regular.start C hr, Settled.start C r, ⟨nofun, nofun⟩, nofun, nofun⟩)
    (fun m l a b ⟨⟨p, x⟩, y, z, v, w⟩ mv => ⟨⟨p, x.moves mv⟩, y.moves mv, z, v, grow mv.suffix w⟩) ?_ ?_
  · rintro m u l c t ⟨⟨p, x⟩, y, z, v, -⟩
    refine (leads_session free x y z).mono fun _ _ e => ⟨⟨p, e.regular⟩, e.settled, e.book, fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      exacts [e.keyless, v q hq]
    · rintro q ⟨⟩
      exact e.ready
  · rintro m u l c t ⟨⟨p, x⟩, y, z, v, w⟩
    have later := leads_inv (g := g) (K := coordinator Φ) (s := B.name) (M := M) (t := t) (l := l)
      (I := fun z => c.log.events <:+ z.2.2.log.events) (fun _ _ _ _ _ a p => a.trans p.suffix) (fun _ x => x.elim)
      ((coordinator Φ).lead c.log.pub B.name t m) (u, [], c) List.suffix_rfl
    exact (((leads_session free x y z).and later).mono fun _ _ e => (h g t l p _ _ _ _ e.1 v (grow e.2 w)).le).value_le
theorem blames : Blames := by
  intro F G _ _ _ N Φ rule B C n free
  refine FixedAndRandom.and (adv_zero (M := model Φ id rule) B free C n _ fun g t l p k₀ v k z e kl _ => goal_zero fun _ links d _ b hb => ?_)
    (adv_zero (M := model Φ id rule) B free C n _ fun g t l p k₀ v k z e kl _ => goal_zero fun safe links d hd b hb => ?_) <;>
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb <;> subst hb
  · exact fun ⟨f, hf, q⟩ => q (e.stands kl (links trivial) f hf)
  · rintro ⟨due, has, nd, q⟩
    cases hv : v.found with
    | nil => exact nd (e.done safe due has hv d hd)
    | cons f fs => exact q f (hv ▸ List.mem_cons_self) (e.stands kl (links trivial) f (hv ▸ List.mem_cons_self))
theorem oneOnlineRound : OneOnlineRound := by
  intro F G _ _ _ N Φ rule B C n free
  refine adv_zero (M := model Φ id rule) B free C n _ fun g t l p k₀ v k z e kl pr => goal_zero fun safe links d hd b hb => ?_
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  subst hb
  rintro ⟨due, has, good, ⟨q, hq, x, hx, prep, timely⟩, nd | long⟩
  · cases hv : v.found with
    | nil => exact nd (e.done safe due has hv d hd)
    | cons f fs =>
      obtain ⟨sub, -, c, hc, bad⟩ := e.stands kl (links trivial) f (hv ▸ List.mem_cons_self)
      exact bad.elim (· (good c (sub hc)).1.1) fun q => q.2 (good c (sub hc))
  · refine absurd (e.quick fun c hc n => ?_) (not_le.2 long)
    have m : c ∈ x.2 := by
      cases t <;> first | exact due.2.2.elim | (cases hx; simpa [Task.parties, Task.old, Task.new] using hc)
    obtain ⟨f, a, b, -, kept⟩ := pr q hq _ _ prep c m n
    exact timely c m ⟨f, a, b, fun u => clean_iff.1 (good c hc).1.1 (kept u)⟩
theorem proves : Proves := by
  intro F G _ _ _ N Φ rule B C n free
  refine adv_zero (M := model Φ id rule) B free C n _ fun g t l p k₀ v k z e kl _ => goal_zero fun safe _ d hd b hb => ?_
  rw [mem_support_fixed_bind] at hb
  obtain ⟨out, hout, hb⟩ := hb
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  subst hb
  rintro ⟨links, due, has, nd, all, holds, -, q⟩
  cases hv : v.found with
  | nil => exact nd (e.done safe due has hv d hd)
  | cons f fs =>
    obtain ⟨c, a, -, w⟩ := e.found f (hv ▸ List.mem_cons_self)
    rcases w with ⟨-, f', m, rfl, n, kept⟩ | ⟨-, x, P, m, rfl, ne⟩ | ⟨w, false'⟩
    · exact clean_iff.1 (all f' (List.mem_append_left _ m) n).1 (kept (all f' (List.mem_append_left _ m) n).2)
    · have := (holds_iff kl).1 ((holds (x, P) rfl).1 c (parties_sign.le a))
      exact ne (by rwa [e.regular.pub] at this)
    · exact q {c} ((convicts_iff hout).2 ⟨c, a, rfl, e.regular.pub ▸ w⟩)
        ⟨by simpa using a, by simp, c, by simp, fun cl => false' fun f' m b => links f' m (b ▸ cl)⟩
theorem twoRounds : TwoRounds := by
  intro F G _ _ _ N Φ pub s t k
  have one : ∀ P y k, (round (Φ := Φ) (place := id) s P y k).Calls Act.isRound 1 := fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩
  have zero : ∀ r, (hashing (Φ := Φ) (place := id) (challenge r)).Calls Act.isRound 0 := fun r => by
    simpa [hashing] using Prog.Calls.via (o := fun _ => false) (o' := Act.isRound) (k := 0) (m := 0)
      (g := fun x => call (Act.oracle (S := scheme Φ) x)) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none (challenge r) 0)
  have all : ∀ a, (∀ P ⊆ t.parties, (gather (Φ := Φ) (place := id) s P k).Calls Act.isRound a) →
      ((coordinator Φ).lead pub s t k).Calls Act.isRound (a + 1) := by
    intro a h
    cases t with
    | prepare _ P => exact ((h P (by simp [Task.parties, Task.old])).map).mono (by omega)
    | sign _ P m =>
      dsimp only
      split_ifs
      · trivial
      · trivial
      · refine (h P (by simp [Task.parties, Task.old])).bind fun k => ?_
        split_ifs
        · trivial
        · exact (one _ _ _).bind (b := 0) fun _ => (zero _).bind (b := 0) fun _ => trivial
    | _ => trivial
  refine ⟨all 1 fun P _ => Prog.Calls.ite trivial (one _ _ _).map, fun h => all 0 fun P sub => ?_⟩
  unfold gather
  dsimp only
  rw [if_pos (filter_eq_empty_iff.2 fun c hc e => by simpa [e] using h c (sub hc))]
  trivial
end Common.Threshold.Rounds.Frost
