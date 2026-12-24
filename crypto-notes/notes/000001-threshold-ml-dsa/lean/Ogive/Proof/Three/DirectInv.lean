import Ogive.Proof.Three.DirectBase
import Ogive.Proof.Three.NamesSem
/-! # What ties the verdicts of an opening to the records -/
noncomputable section
namespace Ogive.Three.Proof.Directing
open Classical Finset Function Common Common.Hop Three.Front Naming
variable {Γ : Setting}
variable (g : Table Γ) (A : Mat) (w : Written Γ) (x₀ : Option Pair)

/-- The true coin. -/
def coinV (pid : Hash) (S : Seats Γ) (d : Hash) : Fin 3 → Key := Hop.eval (tab g A w) (each 3 (halves pid S d))
def pickV (t : Vec 6 Fq) (mu : Bytes) (x : Attempt) (u : Option (Vec 5 ℤ)) : Option Pick :=
  u.bind fun u => Hop.eval (fun z => g (.ora z)) (Γ.ρ.steer .three fips A t mu x.w u)
/-- The verdict at the place m, if it is live. -/
def bitV (s : Γ.Party → Pair) (t : Vec 6 Fq) (pid : Hash) (S : Seats Γ) (mu : Bytes) (d : Hash) (m : ℕ) (x : Attempt) : Bool :=
  (pickV g A t mu x (g (.shf pid S d m))).elim false fun p => decide (verdictV g A w S s x p.c (g (.num d m)) = 1)
theorem steer_pub (t mu x u) : Hop.eval (seenPub g w) (Γ.ρ.steer .three fips A t mu x u) = Hop.eval (fun z => g (.ora z)) (Γ.ρ.steer .three fips A t mu x u) :=
  (only_steer (U := fun z => ∃ y, z = .inl y) (fun y => ⟨y, rfl⟩) ..).eval_congr fun _ ⟨_, e⟩ => e ▸ rfl
/-- No place before m passes. -/
def Clean (y : List Bool) (m : ℕ) : Prop := ∀ m' < m, y[m']? ≠ some true
variable (β : Books Γ) (e : Extra Γ) (lv : Hash → Option (List Bool))
/-- lv holds the verdicts of opened lists. -/
structure Inv : Prop where
  iso : ∀ d, (lv d).isSome = (β.live d).isSome
  fail : ∀ i pid a K x P, β.sent (i, pid, a) = some (K, x) → β.pools pid = some P → ∀ t < K, ∀ c, P.S c = i → Whole g A P.S pid P.toss (a + t) c
  coin : ∀ i d l c q, β.lists (i, d) = some l → e.coined (i, d) = some c → l.more.S q = i → update c (q + 1) 0 = update (coinV g A w l.pid l.more.S d) (q + 1) 0
  shift : ∀ i d l, β.lists (i, d) = some l → (β.live d).isSome → ∀ k < l.places.length,
    w (.shift (coinV g A w l.pid l.more.S d) d k) = some (g (.shf l.pid l.more.S d k))
  bits : ∀ i d l k y, β.key = some k → β.lists (i, d) = some l → lv d = some y → ∀ m x, l.places[m]? = some x → Clean y m →
    y[m]? = some (bitV g A w (allOf k.1 x₀) k.2 l.pid l.more.S l.mu d m x)
  early : ∀ d (t : ℕ) c, (β.closed d)[t]? = some c → ∃ D, (∀ i y, (β.stages (i, d))[t]? = some y → y.done = D) ∧ (c.first = none → Clean ((lv d).getD []) D)

variable {g A w x₀ β e lv} {v : Way} {w' : Written Γ}
section
variable (h : ∀ x, Settled β (pt x) → w' x = w x)
include h
theorem coinV_keep (pid S d) : coinV g A w' pid S d = coinV g A w pid S d :=
  (only_each (U := Settled β) fun _ => only_halves fun _ => ⟨trivial, fun _ => trivial⟩).seen_eq _ _ _ h
theorem verdictV_keep {S s c E} {x : Attempt} (p : (β.pools x.pid).isSome) : verdictV g A w' S s x c E = verdictV g A w S s x c E := by
  have (q : Fin 3) : countV g A w' S s x c q = countV g A w S s x c q := by
    unfold countV nonceV; split_ifs
    · rfl
    · exact (only_count (U := Settled β) ⟨trivial, fun _ => p⟩ ⟨trivial, fun _ => p⟩).seen_eq _ _ _ h
  simp only [verdictV, this]
theorem Inv.table (T : Tidy v β e) (I : Inv g A w x₀ β e lv) : Inv g A w' x₀ β e lv where
  iso := I.iso
  fail := I.fail
  coin := fun i d l c q a b s => by rw [coinV_keep h]; exact I.coin i d l c q a b s
  shift := fun i d l a b k hk => by rw [coinV_keep h, h (.shift _ d k) b]; exact I.shift i d l a b k hk
  bits := fun i d l k y a b c m x hx cl => by
    obtain ⟨P, -, -, -, -, -, -, -, -, -, held⟩ := T.lists.lists i d l b
    obtain ⟨-, P', hP, -⟩ := held x (List.mem_of_getElem? hx)
    rw [I.bits i d l k y a b c m x hx cl]; simp only [bitV, verdictV_keep h (x := x) (by rw [hP]; rfl)]
  early := I.early
end
/-- The draws of hidden groups for a complete content do not fail. -/
theorem whole_complete (T : TidyBlocks β e) (I : Inv g A w x₀ β e lv) {pid a K cm sum P} (hP : β.pools pid = some P) (C : β.Complete P.S pid a K cm sum)
    {t} (ht : t < K) (c : Fin 3) : Whole g A P.S pid P.toss (a + t) c := fun hc => by
  obtain ⟨o, ho, rfl, -⟩ := C c ((hidden_iff _ _).1 hc).1
  obtain ⟨x, -, hs, -⟩ := T.opens _ _ _ _ ho
  exact I.fail _ _ _ _ _ P hs hP t ht c rfl hc
theorem whole_held (T : TidyBlocks β e) (I : Inv g A w x₀ β e lv) {i x P'} (h : Held β e i x) (hP : β.pools x.pid = some P') (c : Fin 3) :
    Whole g A P'.S x.pid x.toss x.j c := by
  obtain ⟨a, o, u, P, t, -, -, hp, hP', ht, hx⟩ := h
  obtain rfl : P = P' := Option.some.inj (hP'.symm.trans hP)
  obtain ⟨-, P₁, h₁, cm, sum, C⟩ := T.plan _ _ _ _ hp
  obtain rfl : P₁ = P := Option.some.inj ((show β.pools x.pid = some P₁ from h₁).symm.trans hP)
  have := whole_complete T I hP C ht c
  rwa [show x.toss = P₁.toss by rw [hx], show x.j = a + t by rw [hx]]
theorem whole_listed (T : Tidy v β e) (I : Inv g A w x₀ β e lv) {i d l P x} (h : β.at i d = some (l, P)) (hx : x ∈ l.places) (c : Fin 3) :
    Whole g A P.S x.pid x.toss x.j c := by
  obtain ⟨P₀, -, -, -, hS, -, -, -, -, -, held⟩ := T.lists.lists i d l (at_some h).1
  obtain ⟨hd, P', hP, e'⟩ := held x hx
  rw [← (at_facts T h).2.2.2.1, hS, ← e']; exact whole_held T.blocks I hd hP c
/-- A coin that passed at all honest parties is the true one. -/
theorem coin_true (T : Tidy v β e) (I : Inv g A w x₀ β e lv) {i d l P c} (h : β.at i d = some (l, P)) (all : ∀ q, P.S q ≠ Γ.u → e.coined (P.S q, d) = some c) :
    c = coinV g A w l.pid P.S d := by
  obtain ⟨S, seat, hon, hS, -⟩ := at_facts T h
  have one (q) (hq : P.S q ≠ Γ.u) (b : Fin 3) (hb : b ≠ q + 1) : c b = coinV g A w l.pid P.S d b := by
    have hl : (β.lists (P.S q, d)).isSome := by
      by_contra n
      have := (T.lists.empty _ (Option.not_isSome_iff_eq_none.1 n)).2.2.2.1; rw [all q hq] at this; cases this
    have := congrFun (I.coin _ d l c q (at_some (at_other T h hl)).1 (all q hq) (by rw [hS])) b
    rwa [update_of_ne hb, update_of_ne hb, hS] at this
  funext b
  by_cases hb : b = P.p + 1
  · obtain ⟨q, ne, hq⟩ := other_honest S P.p
    exact one q hq b fun e => ne (add_right_cancel (e.symm.trans hb))
  · exact one P.p (seat ▸ hon) b hb

/-! ## The first pass of a stage -/
theorem findIdx_first {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ (k : ℕ) x, l[k]? = some x → (∀ j < k, ∀ y, l[j]? = some y → p y = false) → p x = q x) →
    l.findIdx? p = l.findIdx? q
  | [], _ => rfl
  | a :: l, h => by
    have h0 := h 0 a rfl nofun
    rw [List.findIdx?_cons, List.findIdx?_cons, ← h0]
    split_ifs with c
    · rfl
    · rw [findIdx_first fun k x hx hj => h (k + 1) x hx fun j hjk y hy => by
        rcases j with _ | j
        · cases hy; simpa using c
        · exact hj j (by omega) y hy]
theorem first_eq {y : List Bool} {b : ℕ → Bool} {start n : ℕ} {places : List (ℕ × Attempt × Pick)} (c : Clean y start)
    (hb : ∀ m < start + n, Clean y m → y[m]? = some (b m)) (sorted : (places.map (·.1)).Pairwise (· < ·)) (inside : ∀ z ∈ places, z.1 < start + n)
    (miss : ∀ m, start ≤ m → m < start + n → b m → m ∈ places.map (·.1)) :
    firstOf y places = places.findIdx? (fun z => b z.1) ∧ (firstOf y places = none → Clean y (start + n)) := by
  have key (m₀ : ℕ) (h₀ : m₀ ≤ start + n) (h : ∀ z ∈ places, z.1 < m₀ → y[z.1]? ≠ some true) : Clean y m₀ := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases lt : m < start
      · exact c m lt
      · intro t
        have e := hb m (by omega) fun j hj => ih j hj (by omega)
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (miss m (by omega) (by omega) (Option.some.inj (e.symm.trans t)))
        exact h z hz hm t
  refine ⟨findIdx_first fun k x hx hj => ?_, fun none => key _ le_rfl fun z hz _ => ?_⟩
  · have lt := inside x (List.mem_of_getElem? hx)
    rw [hb _ lt (key _ lt.le fun z hz zx => ?_)]
    · cases b x.1 <;> simp
    · obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hz
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
      have : j < k := by
        by_contra ge
        rcases (not_lt.1 ge).eq_or_lt with rfl | gt
        · exact lt_irrefl _ zx
        · have := List.pairwise_iff_getElem.1 sorted k j (by simpa) (by simpa) gt
          simp only [List.getElem_map] at this; omega
      simpa using hj j this _ (List.getElem?_eq_getElem hj')
  · simpa using List.findIdx?_eq_none_iff.1 none z hz
theorem firstBit_idx {α : Type} {l : List α} (len : l.length ≤ 64) (f : α → ZMod 2) :
    firstBit l.length (fun m => l[m.val]?.elim 0 f) = l.findIdx? fun z => decide (f z = 1) := by
  refine Option.ext fun k => ?_
  rw [firstBit_some, List.findIdx?_eq_some_iff_getElem]
  refine ⟨fun ⟨_, a, b, c⟩ => ⟨a, by simpa [a] using b, fun j hj => ?_⟩, fun ⟨a, b, c⟩ => ⟨by omega, a, by simpa [a] using b, fun m hm => ?_⟩⟩
  · have := c ⟨j, by omega⟩ hj
    simp only [List.getElem?_eq_getElem (lt_trans hj a), Option.elim] at this; simp [this]
  · have := c m hm
    simp only [List.getElem?_eq_getElem (lt_trans hm a), Option.elim]
    exact (bit_cases _).resolve_right (by simpa using this)
end Ogive.Three.Proof.Directing
