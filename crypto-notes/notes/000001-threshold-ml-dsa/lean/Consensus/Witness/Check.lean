import Consensus.Witness.Variant
import Consensus.Proof.Bytes
/-! # A toy suite, and tests that the kernel can run

In the toy suite a digest is the last 48 bytes of the input, and a signature is the one byte of the key. Anyone can forge
and collide. The tests below show of a given log that it holds no forgery and no collision, that each call met its rule,
and that a premise on a term holds. -/
noncomputable section
namespace Consensus.Witness
open Common Finset

def toy : Suite where
  hash _ x := ⟨(List.replicate 48 0 ++ x).drop x.length, by
    rw [List.length_drop, List.length_append, List.length_replicate, Nat.add_sub_cancel]⟩
  keyLen := 1
  keygen := (fun b : Fin 256 => ([b], [b])) <$> unif (Fin 256)
  sign sk _ := pure (some sk)
  verify pk _ sig := sig == pk
/-- A chain on the toy suite whose application passes every block. -/
def chain (L : ℕ) (_genesis : Header) : Setting := { toy with length := L, valid := fun _ _ => true }

deriving instance DecidableEq for Grounds, Reason, Call
variable (v : Switch) (G : Setting) (log : Log) (T : Term)

instance (b : Bool) (P Q : Prop) [p : Decidable P] [q : Decidable Q] : Decidable (bif b then P else Q) :=
  match b with | true => p | false => q
instance (c : Call) : Decidable (Did log c) :=
  decidable_of_iff (c ∈ log.map Prod.fst) (by simp [Did])
def acceptedB (h : Header) : Bool := log.any fun | (.accept T' h' _, _) => h' == h && T' == T | _ => false
theorem acceptedB_iff (h : Header) : acceptedB log T h = true ↔ Accepted log T h := by
  simp only [acceptedB, List.any_eq_true, Accepted, Did]
  constructor
  · rintro ⟨⟨c, r⟩, m, e⟩
    cases c <;> simp at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, _, m⟩
  · rintro ⟨w, r, m⟩; exact ⟨_, m, by simp⟩
instance (h : Header) : Decidable (Accepted log T h) := decidable_of_iff _ (acceptedB_iff log T h)
def heldB (h : Header) : Bool := log.any fun | (.accept _ h' _, _) => h' == h | _ => false
theorem heldB_iff (h : Header) : heldB log h = true ↔ ∃ T, Accepted log T h := by
  simp only [heldB, List.any_eq_true, Accepted, Did]
  constructor
  · rintro ⟨⟨c, r⟩, m, e⟩
    cases c <;> simp at e
    subst e
    exact ⟨_, _, _, m⟩
  · rintro ⟨T, w, r, m⟩; exact ⟨_, m, by simp⟩
instance (h : Header) : Decidable (∃ T, Accepted log T h) := decidable_of_iff _ (heldB_iff log h)
instance {α : Type} (o : Option α) (P : α → Prop) [DecidablePred P] : Decidable (∃ m, o = some m ∧ P m) :=
  match o with
  | some a => decidable_of_iff (P a) (by simp)
  | none => isFalse (by simp)
instance (j i : ℕ) : Decidable (Holds log T j i) := by unfold Holds; infer_instance
instance (i : ℕ) : Decidable (Live log i) := by unfold Live; infer_instance
instance (h : Header) : Decidable h.IsTurn := by unfold Header.IsTurn; infer_instance
instance (L n : ℕ) : Decidable (IsLast L n) := by unfold IsLast; infer_instance
instance (S : Suite) : Decidable (T.Fits S) := by unfold Term.Fits; infer_instance
instance (S : Suite) (L : ℕ) (y x : Header) : Decidable (Follows S L y x) := by unfold Follows; infer_instance
instance (L : ℕ) (g y x : Header) : Decidable (Link (chain L g) y x) :=
  decidable_of_iff (Follows toy L y x ∧ x.domain = if y.IsTurn then digest toy y else y.domain) (by
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, by simp [chain], by convert b using 2; rfl⟩
    · rintro ⟨a, -, b⟩; exact ⟨a, by convert b using 2; rfl⟩)
instance (S : Suite) (j : ℕ) (s : Subject) (sig : Bytes) : Decidable (SignsV v S T j s sig) := by
  unfold SignsV; infer_instance
instance (S : Suite) (s : Subject) (c : Cert) : Decidable (PassesV v S T s c) := by unfold PassesV; infer_instance
def conflictB : Subject → Subject → Bool
  | .notarize p, .notarize r | .finalize p, .finalize r => p.epoch == r.epoch && p.view == r.view && p != r
  | .nullify e w, .finalize p | .finalize p, .nullify e w => p.epoch == e && p.view == w
  | _, _ => false
theorem conflictB_iff (s s' : Subject) : conflictB s s' = true ↔ ∃ e, Conflict e s s' := by
  cases s <;> cases s' <;> simp [conflictB, Conflict] <;> grind
instance (s s' : Subject) : Decidable (∃ e, Conflict e s s') := decidable_of_iff _ (conflictB_iff s s')
instance (S : Suite) (j : ℕ) (s : Subject) (sig : Bytes) (s' : Subject) (sig' : Bytes) :
    Decidable (EvidenceV v S T j s sig s' sig') := by unfold EvidenceV; infer_instance
instance (e : ℕ) (y : Header) : Decidable (OriginV v G log T e y) := by unfold OriginV; infer_instance
instance (a b : U64) (P : U64 → Prop) [DecidablePred P] : Decidable (∀ w, a < w → w < b → P w) :=
  decidable_of_iff ((List.range' (a + 1) (b - a - 1)).all (fun k => decide (P (.ofNat _ k))) = true) (by
    simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range'_1]
    constructor
    · intro h w h1 h2
      have := h w ⟨h1, by have := Fin.lt_def.1 h1; have := Fin.lt_def.1 h2; omega⟩
      rwa [show Fin.ofNat (2 ^ 64) w = w from Fin.ext (Nat.mod_eq_of_lt w.2)] at this
    · intro h k ⟨h1, h2⟩
      have hb := b.2
      have hk : (Fin.ofNat (2 ^ 64) k : ℕ) = k := Nat.mod_eq_of_lt (by omega)
      exact h _ (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega)))
def parentB (seen : List Subject) (e w : U64) (d : Bytes) : Bool :=
  seen.any fun | .notarize r | .finalize r => r.epoch == e && r.view == w && r.payload == d | _ => false
theorem parentB_iff (seen : List Subject) (e w : U64) (d : Bytes) : parentB seen e w d = true ↔
    ∃ u, let r : Proposal := ⟨e, w, u, d⟩; .notarize r ∈ seen ∨ .finalize r ∈ seen := by
  simp only [parentB, List.any_eq_true]
  constructor
  · rintro ⟨s, m, h⟩
    cases s <;> simp at h
    all_goals (rename_i p; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; exact ⟨p.parent, by simp [m]⟩)
  · rintro ⟨u, h | h⟩ <;> exact ⟨_, h, by simp⟩
instance (seen : List Subject) (e w : U64) (d : Bytes) :
    Decidable (∃ u, let r : Proposal := ⟨e, w, u, d⟩; .notarize r ∈ seen ∨ .finalize r ∈ seen) :=
  decidable_of_iff _ (parentB_iff seen e w d)
instance (m : Bytes) : Decidable (VoteShaped m) := by unfold VoteShaped; infer_instance
instance (L : ℕ) (z : Header) (g : Grounds) (s : Subject) : Decidable (RuleV v (chain L z) log T g s) := by
  cases s <;> unfold RuleV <;> infer_instance
instance (h : Header) (why : Reason) : Decidable (EnoughV v G log T h why) := by
  cases why <;> unfold EnoughV <;> infer_instance

/-! ## Each call met its rule -/

/-- A message whose body has a kind above 3 is no vote and no attestation. -/
def foreignB (m : Bytes) : Bool :=
  4 ≤ ((m.drop (15 + (bif v.domain then 48 else 0) + bif v.index then 4 else 0)).headD 0).val
theorem foreign (m : Bytes) (h : foreignB v m = true) (S : Suite) (j : ℕ) (s : Subject) : m ≠ messageV v S T j s := by
  rintro rfl
  have e : (messageV v S T j s).drop (15 + (bif v.domain then 48 else 0) + bif v.index then 4 else 0) = s.body := by
    have a : (ascii "simplex-lists").length = 13 := by decide
    have : messageV v S T j s = (0 :: 0 :: (ascii "simplex-lists" ++ (bif v.domain then (T.domain S).1 else []) ++
      bif v.index then be 4 j else [])) ++ s.body := rfl
    rw [this]
    apply List.drop_left'
    have := (T.domain S).2
    cases v.domain <;> cases v.index <;> simp [a, length_be, this]
  simp only [foreignB, e, decide_eq_true_eq] at h
  cases s <;> simp [Subject.body] at h
/-- A message that foreignB passes has no vote's shape. -/
theorem not_shaped (m : Bytes) (h : foreignB real m = true) : ¬ VoteShaped m := by
  rintro ⟨-, k, hk, hk3⟩
  have e : (m.drop 67).headD 0 = k := by rw [List.headD_eq_head?_getD, List.head?_drop, hk]; rfl
  have h' : 4 ≤ ((m.drop 67).headD 0).val := by simpa [foreignB, real] using h
  rw [e] at h'
  omega
def launchedB : Bool := log.any fun | (.launch _, _) => true | _ => false
theorem launchedB_iff : launchedB log = false ↔ ∀ g', ¬ Did log (.launch g') := by
  unfold launchedB Did
  rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
  constructor
  · rintro h g' ⟨r, m⟩; exact h ⟨_, m, rfl⟩
  · rintro h ⟨⟨c, r⟩, m, e⟩; cases c <;> simp at e; exact h _ ⟨r, m⟩
def allowedB (L : ℕ) (z : Header) : Call → Bool
  | .draw => true
  | .launch g => decide (g.height = 0) && !launchedB log
  | .vote i T j s g => decide (Live log i ∧ T.Fits toy ∧ Holds log T j i ∧
      (∀ l ∈ g.lists, PassesV v toy T l.1 l.2 ∧ quorumV v T.size ≤ l.2.length) ∧ RuleV v (chain L z) log T g s)
  | .other i m => decide (Live log i) && foreignB v m && (!(v.domain && v.index) || foreignB real m)
  | .erase i | .corrupt i => decide (Live log i)
  | .accept T h why => decide (T.Fits toy ∧ (Did log (.launch T.turn) ∨ ∃ T', Accepted log T' T.turn) ∧
      (∀ l ∈ why.lists (chain L z) h, PassesV v toy T l.1 l.2) ∧ EnoughV v (chain L z) log T h why)
  | .fetch x y => decide (x.parent = digest toy y ∧ bif v.top then x.height ≠ 0 else True)
  | .accuse T j s sig s' sig' => decide (T.Fits toy ∧ EvidenceV v toy T j s sig s' sig')
theorem allowed {v log L z c} (h : allowedB v log L z c = true) : AllowedV v (chain L z) log c := by
  cases c with
  | draw => trivial
  | launch g =>
    simp only [allowedB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    exact ⟨h.1, (launchedB_iff log).1 h.2⟩
  | other i m =>
    simp only [allowedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, ?_⟩
    cases hv : v.domain && v.index
    · simp only [cond_false]; exact fun T j s => foreign v T m h2 _ j s
    · simp only [cond_true]; simp [hv] at h3; exact not_shaped m h3
  | _ => simp only [allowedB] at h; have := of_decide_eq_true h; exact this
/-- The test passes at each call, given the log before it. -/
def eachB (test : Log → Call → Bool) : Log → Bool
  | [] => true
  | x :: early => test early x.1 && eachB test early
theorem each {test : Log → Call → Bool} : ∀ {log}, eachB test log = true → ∀ c r early, (c, r) :: early <:+ log →
    test early c = true
  | [], _, _, _, _, s => by simp at s
  | x :: rest, h, c, r, early, s => by
    simp only [eachB, Bool.and_eq_true] at h
    rcases List.suffix_cons_iff.1 s with e | s
    · cases e; exact h.1
    · exact each h.2 c r early s
theorem sound {v log L z} (h : eachB (allowedB v · L z) log = true) : SoundV v (chain L z) log :=
  fun c r early s => allowed (each h c r early s)

/-! ## No forgery -/

def shownB : Call → List (Term × Subject × ℕ × Bytes)
  | .vote _ T _ _ g => g.lists.flatMap fun l => l.2.map fun x => (T, l.1, x)
  | .accept T h why => (why.lists G h).flatMap fun l => l.2.map fun x => (T, l.1, x)
  | .accuse T j s sig s' sig' => [(T, s, j, sig), (T, s', j, sig')]
  | _ => []
theorem shows_eq (c : Call) : showsV v G c = (shownB G c).map fun x =>
    .shown ((x.1.seats[x.2.2.1]?.map (·.key)).getD []) (messageV v (S G) x.1 x.2.2.1 x.2.1) x.2.2.2 := by
  cases c <;> simp [showsV, shownB, List.map_flatMap, Function.comp_def]
/-- Key i was asked earlier for a vote with the same message. -/
def askedB (i j : ℕ) (s : Subject) : Bool := log.any fun
  | (.vote i' T' j' s' _, _) => i' == i && s' == s && (!v.index || j' == j) && (!v.domain || T'.turn == T.turn)
  | _ => false
def cleanB (ks : List Bytes) (c : Call) : Bool := (shownB G c).all fun x => (List.range ks.length).all fun i =>
  ks[i]? != some ((x.1.seats[x.2.2.1]?.map (·.key)).getD []) || decide (Did log (.corrupt i)) ||
    askedB v log x.1 i x.2.2.1 x.2.1
theorem clean {v G log} (h : eachB (cleanB v G · (keys log)) log = true) : CleanV v G log := by
  intro c r early s pk m sig hm _ i hi hc
  have := each h c r early s
  rw [shows_eq, List.mem_map] at hm
  obtain ⟨x, hx, e⟩ := hm
  cases e
  simp only [cleanB, List.all_eq_true, List.mem_range] at this
  have := this x hx i (List.getElem?_eq_some_iff.1 hi).1
  simp only [hi, bne_self_eq_false, hc, decide_false, Bool.false_or, askedB, List.any_eq_true] at this
  obtain ⟨⟨c', r'⟩, m', e⟩ := this
  cases c' <;> simp at e
  obtain ⟨⟨⟨rfl, rfl⟩, e1⟩, e2⟩ := e
  refine .inl ⟨_, _, _, _, ?_, _, m'⟩
  unfold messageV Term.domain
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> simp [e1, e2]

/-! ## No collision -/

def apartB (us : List (Bytes × Bytes)) : Bool :=
  (hashed log).all (· ∈ us) && decide (us.map fun x => (G.hash x.1 x.2).1).Nodup
theorem apart {G log} (us) (h : apartB G log us = true) : Apart G log := by
  simp only [apartB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro x hx y hy e
  exact List.inj_on_of_nodup_map h.2 (h.1 x hx) (h.1 y hy) (congrArg (·.1) e)

/-! ## Premises on a term -/

def votesB (j i : ℕ) : List Subject := log.filterMap fun
  | (.vote i' T' j' s _, _) => if i' = i ∧ j' = j ∧ T' = T then some s else none
  | _ => none
def twiceB (j i : ℕ) : Bool := (votesB log T j i).any fun s => (votesB log T j i).any (conflictB s)
theorem twiceB_iff (j i : ℕ) : twiceB log T j i = true ↔ ∃ e, Twice log T e j i := by
  have (s : Subject) : s ∈ votesB log T j i ↔ ∃ g, Did log (.vote i T j s g) := by
    simp only [votesB, List.mem_filterMap, Did]
    constructor
    · rintro ⟨⟨c, r⟩, m, e⟩
      cases c <;> simp at e
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
      exact ⟨_, _, m⟩
    · rintro ⟨g, r, m⟩; exact ⟨_, m, by simp⟩
  simp only [twiceB, List.any_eq_true, this, conflictB_iff, Twice]
  constructor
  · rintro ⟨s, ⟨g, a⟩, s', ⟨g', b⟩, e, c⟩; exact ⟨e, s, s', g, g', c, a, b⟩
  · rintro ⟨e, s, s', g, g', c, a, b⟩; exact ⟨s, ⟨g, a⟩, s', ⟨g', b⟩, e, c⟩
/-- Some honest key that the member lists meets the test. -/
def someB (test : ℕ → Bool) (j : ℕ) : Bool :=
  (List.range (keys log).length).any fun i => decide (Holds log T j i) && test i
theorem someB_iff (test : ℕ → Bool) (j : ℕ) : someB log T test j = true ↔ ∃ i, Holds log T j i ∧ test i = true := by
  simp only [someB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, _, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, ⟨m, a, b⟩, h⟩; exact ⟨i, (List.getElem?_eq_some_iff.1 b).1, ⟨m, a, b⟩, h⟩
def fewB : Bool := #{j ∈ range T.size |
  someB log T (fun i => !decide (Did log (.corrupt i)) && !twiceB log T j i) j = false} ≤ faults T.size + v.extra
theorem few {v log T} (h : fewB v log T = true) : FewV v log T := by
  intro e
  refine le_trans (card_le_card fun j hj => ?_) (of_decide_eq_true h)
  simp only [mem_filter, ← Bool.not_eq_true, someB_iff] at hj ⊢
  refine ⟨hj.1, fun ⟨i, a, b⟩ => hj.2 ⟨i, a, ?_⟩⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, twiceB_iff] at b
  exact ⟨by simpa using b.1, fun t => b.2 ⟨e, t⟩⟩
/-- More than f members list leaked keys alone. -/
def manyB : Bool := faults T.size < #{j ∈ range T.size | someB log T (fun i => !decide (Did log (.corrupt i))) j = false}
theorem many {log T} (h : manyB log T = true) : ¬ Few log T := by
  intro f
  refine absurd (le_trans (card_le_card fun j hj => ?_) (f 0)) (not_le.2 (of_decide_eq_true h))
  simp only [mem_filter, ← Bool.not_eq_true, someB_iff] at hj ⊢
  exact ⟨hj.1, fun ⟨i, a, b, _⟩ => hj.2 ⟨i, a, by simpa using b⟩⟩
/-- The term was settled k calls before the end. -/
def settledB (k : ℕ) : Bool := fewB v (log.drop k) T && faults T.size < #{j ∈ range T.size | someB (log.drop k) T
  (fun i => decide ((bif v.erasure then Did (log.drop k) (.erase i) else True) ∧ ¬ Did (log.drop k) (.corrupt i))) j = true}
    + v.shortErased
theorem settled {v log T} (k) (h : settledB v log T k = true) : SettledV v log T := by
  simp only [settledB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨_, List.drop_suffix k log, few h.1, lt_of_lt_of_le h.2 (Nat.add_le_add_right (card_le_card fun j hj => ?_) _)⟩
  simp only [mem_filter, someB_iff, decide_eq_true_eq] at hj ⊢
  exact hj

/-! ## Two headers of one height -/

theorem above_height {G : Setting} {log : Log} {x y : Header} (h : Above G log x y) : x = y ∨ x.height < y.height := by
  induction h with
  | refl => exact .inl rfl
  | tail _ l ih =>
    have := l.1.1.1
    rcases ih with rfl | ih
    · exact .inr (Fin.lt_def.2 (by omega))
    · exact .inr (Fin.lt_def.2 (by have := Fin.lt_def.1 ih; omega))
theorem forked {v G log x y} (a : TrustedV v log x) (b : TrustedV v log y) (h : x.height = y.height ∧ x ≠ y) :
    ForkedV v G log := by
  refine ⟨x, y, a, b, fun c => ?_, fun c => ?_⟩ <;> rcases above_height c with c | c
  exacts [h.2 c, c.ne h.1, h.2 c.symm, c.ne' h.1]
/-- All three facts on a log. -/
def goodB (L : ℕ) (z : Header) (us : List (Bytes × Bytes)) : Bool :=
  eachB (allowedB v · L z) log && eachB (cleanB v (chain L z) · (keys log)) log && apartB (chain L z) log us
theorem broken {v L z log} (us) (hL : 2 ≤ L) (_hz : z.height = 0) (h : goodB v log L z us = true)
    (f : ForkedV v (chain L z) log ∨ Framed log) : ¬ CoreV v := by
  simp only [goodB, Bool.and_eq_true] at h
  intro c
  have := c (chain L z) log hL (sound h.1.1) (clean h.1.2) (apart us h.2)
  exact f.elim this.1 this.2

/-! ## Pieces of runs -/

def dig (a b : Fin 256) : Digest := ⟨a :: (List.replicate 46 0 ++ [b]), rfl⟩
def nothing : Digest := .replicate 48 0
/-- A committee from pairs of identity and key. -/
def committee (l : List (Fin 256 × Fin 256)) : Committee := l.map fun x => ⟨dig 0 x.1, [x.2]⟩
/-- The toy digest of a committee whose last member has this identity and key. -/
def names (id key : Fin 256) : Digest := ⟨List.replicate 46 0 ++ [id, key], rfl⟩
/-- A header whose digest is `dig 1 tag`, with parent and domain given by their tags. -/
def header (height : U64) (parent domain : Fin 256) (next : Digest) (tag : Fin 256) : Header :=
  ⟨height, dig 1 parent, dig 1 domain, next, dig 1 tag⟩
def proposal (e w u : U64) (h : Header) : Proposal := ⟨e, w, u, h.body.1⟩
/-- The list signed by the members js. -/
def cert (T : Term) (js : List ℕ) : Cert := js.map fun j => (j, (T.seats[j]?.map (·.key)).getD [])
/-- Keys 0 to n - 1 are drawn, and key i is the byte i. -/
def draws (n : ℕ) : Log := (List.range n).map fun i => (.draw, some [.ofNat 256 i])
/-- The members js sign s, where member j holds key base + j. -/
def votes (T : Term) (base : ℕ) (js : List ℕ) (s : Subject) (g : Grounds) : Log :=
  js.map fun j => (.vote (base + j) T j s g, some [.ofNat 256 (base + j)])
def leaks (is : List ℕ) : Log := is.map fun i => (.corrupt i, some [.ofNat 256 i])
def erasures (is : List ℕ) : Log := is.map fun i => (.erase i, none)
def accepts (T : Term) (h : Header) (why : Reason) : Log := [(.accept T h why, none)]
/-- The members js notarize x on y, given the lists l, and the members ks then finalize it. -/
def round (T : Term) (base : ℕ) (js ks : List ℕ) (e w u : U64) (y x : Header) (l : List (Subject × Cert) := []) : Log :=
  votes T base js (.notarize (proposal e w u x)) ⟨x, y, l⟩ ++
    votes T base ks (.finalize (proposal e w u x)) ⟨x, y, [(.notarize (proposal e w u x), cert T js)]⟩
def attests (T : Term) (base : ℕ) (js : List ℕ) (h : Header) : Log :=
  votes T base js (.attest h.height h.body.1) ⟨h, h, []⟩

end Consensus.Witness
