import RegisteredClaims.LedgerPaths
/-! Lemma 8 of ledger-registered-claims, and the deterministic part of Theorem 3. Trees have any depth. -/
namespace HashProofs.NullifierCovers

variable {K : Type*} [Zero K] (F : K → Bool → K)

/-- an epoch from its bits, most significant first -/
def num : List Bool → ℕ
  | [] => 0
  | b :: s => b.toNat * 2 ^ s.length + num s

/-- walk down from the key k -/
def desc (k : K) : List Bool → K
  | [] => k
  | b :: s => desc (F k b) s
/-- the key at a node, given the two children ch of the top: for an occurrence these are F(mk, (root, c)) -/
def key (ch : Bool → K) : List Bool → K
  | [] => 0
  | b :: s => desc F (ch b) s

/-- the interval of the node pre ++ [0], with n levels below it, meets [a, U) -/
def Meets (a U : ℕ) (pre : List Bool) (n : ℕ) : Prop :=
  ∃ s : List Bool, s.length = n ∧ a ≤ num (pre ++ false :: s) ∧ num (pre ++ false :: s) < U

open Classical in
/-- Cov, below the node pre of the walk to leaf U; the whole cover has pre = [] -/
noncomputable def cov (a U : ℕ) : List Bool → (Bool → K) → List Bool → List K
  | _, _, [] => []
  | pre, ch, b :: s => (if b = true ∧ Meets a U pre s.length then ch false else 0) :: cov a U (pre ++ [b]) (F (ch b)) s

def val : List K → List Bool → List Bool → K
  | k :: ks, u :: us, i :: is => if u = i then val ks us is else desc F k is
  | _, _, _ => 0

/-- Res, from the cutoff u to the cutoff v, whose number is V -/
noncomputable def res (a V : ℕ) : List Bool → List K → List Bool → List Bool → List K
  | pre, k :: ks, u :: us, v :: vs =>
    if u = v then k :: res a V (pre ++ [v]) ks us vs else 0 :: cov F a V (pre ++ [v]) (F k) vs
  | _, _, _, _ => []

theorem num_lt : ∀ s : List Bool, num s < 2 ^ s.length
  | [] => by simp [num]
  | b :: s => by have := num_lt s; cases b <;> simp [num, pow_succ] <;> omega

theorem num_append (s : List Bool) : ∀ pre : List Bool, num (pre ++ s) = num pre * 2 ^ s.length + num s
  | [] => by simp [num]
  | b :: pre => by simp [num, num_append s pre, pow_add]; ring

theorem lt_cons {i u : Bool} {is us : List Bool} (hl : is.length = us.length) (h : num (i :: is) < num (u :: us)) :
    (i = u ∧ num is < num us) ∨ (i = false ∧ u = true) := by
  have := num_lt is; have := num_lt us
  cases i <;> cases u <;> simp_all [num]
  omega

/-- a left sibling of the walk to u lies below u -/
theorem left_lt (pre s us : List Bool) (hl : s.length = us.length) :
    num (pre ++ false :: s) < num (pre ++ true :: us) := by
  have := num_lt s
  simp only [num_append, num, List.length_cons, hl] at *
  simp; omega

theorem val_cov_aux (a U : ℕ) : ∀ (us is pre : List Bool) (ch : Bool → K), is.length = us.length →
    a ≤ num (pre ++ is) → num (pre ++ is) < U → num is < num us → val F (cov F a U pre ch us) us is = key F ch is
  | [], [], _, _, _, _, _, h => by simp at h
  | u :: us, i :: is, pre, ch, hl, ha, hU, h => by
    have hl' : is.length = us.length := by simpa using hl
    rcases lt_cons hl' h with ⟨rfl, h'⟩ | ⟨rfl, rfl⟩
    · simp only [cov, val, if_true]
      rw [val_cov_aux a U us is _ _ hl' (by simpa using ha) (by simpa using hU) h']
      cases is with
      | nil => cases us <;> simp_all [num]
      | cons => rfl
    · have : Meets a U pre us.length := ⟨is, hl', ha, hU⟩
      simp [cov, val, this, key]

theorem val_res_aux (a V : ℕ) : ∀ (ks : List K) (us vs is pre : List Bool), ks.length = us.length →
    vs.length = us.length → is.length = us.length → a ≤ num (pre ++ is) → num (pre ++ is) < V →
    num is < num vs → num vs < num us → val F (res F a V pre ks us vs) vs is = val F ks us is
  | [], [], [], [], _, _, _, _, _, _, h, _ => by simp at h
  | k :: ks, u :: us, v :: vs, i :: is, pre, l1, l2, l3, ha, hV, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at l1 l2 l3
    rcases lt_cons l2 h2 with ⟨rfl, h2'⟩ | ⟨rfl, rfl⟩
    · rcases lt_cons (l3.trans l2.symm) h1 with ⟨rfl, h1'⟩ | ⟨rfl, rfl⟩
      · simp only [res, val, if_true]
        exact val_res_aux a V ks us vs is _ l1 l2 l3 (by simpa using ha) (by simpa using hV) h1' h2'
      · simp [res, val]
    · rcases lt_cons (l3.trans l2.symm) h1 with ⟨rfl, h1'⟩ | ⟨-, h⟩
      · simp only [res, val, Bool.true_eq_false, if_false, if_true]
        rw [val_cov_aux F a V vs is _ _ (l3.trans l2.symm) (by simpa using ha) (by simpa using hV) h1']
        cases is with
        | nil => obtain rfl := List.length_eq_zero_iff.mp (l2.trans l3.symm); simp at h1'
        | cons => rfl
      · simp at h

theorem res_cov_aux (a : ℕ) : ∀ (us vs pre : List Bool) (ch : Bool → K), vs.length = us.length →
    a ≤ num (pre ++ vs) → num vs < num us →
    res F a (num (pre ++ vs)) pre (cov F a (num (pre ++ us)) pre ch us) us vs = cov F a (num (pre ++ vs)) pre ch vs
  | [], [], _, _, _, _, h => by simp at h
  | u :: us, v :: vs, pre, ch, hl, ha, h => by
    have hl' : vs.length = us.length := by simpa using hl
    rcases lt_cons hl' h with ⟨rfl, h'⟩ | ⟨rfl, rfl⟩
    · have ih := res_cov_aux a us vs (pre ++ [v]) (F (ch v)) hl' (by simpa using ha) h'
      simp only [List.append_assoc, List.singleton_append] at ih
      simp only [cov, res, if_true, ih, hl']
      congr 1
      cases v
      · simp
      · have : Meets a (num (pre ++ true :: us)) pre us.length ↔ Meets a (num (pre ++ true :: vs)) pre us.length :=
          ⟨fun ⟨s, l, x, _⟩ => ⟨s, l, x, left_lt _ _ _ (l.trans hl'.symm)⟩, fun ⟨s, l, x, _⟩ => ⟨s, l, x, left_lt _ _ _ l⟩⟩
        rw [hl', propext this]
    · have : Meets a (num (pre ++ true :: us)) pre us.length := ⟨vs, hl', ha, left_lt _ _ _ hl'⟩
      simp [cov, res, this]

/-- the cover of [a, u), and the restriction from u to v -/
noncomputable def Cov (ch : Bool → K) (a : ℕ) (u : List Bool) : List K := cov F a (num u) [] ch u
noncomputable def Res (ks : List K) (a : ℕ) (u v : List Bool) : List K := res F a (num v) [] ks u v

/-- Lemma 8(i) -/
theorem val_Cov (ch : Bool → K) (a : ℕ) (u i : List Bool) (hl : i.length = u.length) (ha : a ≤ num i)
    (hu : num i < num u) : val F (Cov F ch a u) u i = key F ch i :=
  val_cov_aux F a _ u i [] ch hl ha hu hu
/-- Lemma 8(ii) -/
theorem val_Res (ks : List K) (a : ℕ) (u v i : List Bool) (l1 : ks.length = u.length) (l2 : v.length = u.length)
    (l3 : i.length = u.length) (ha : a ≤ num i) (h1 : num i < num v) (h2 : num v < num u) :
    val F (Res F ks a u v) v i = val F ks u i :=
  val_res_aux F a _ ks u v i [] l1 l2 l3 ha h1 h1 h2
/-- Lemma 8(iii) -/
theorem Res_Cov (ch : Bool → K) (a : ℕ) (u v : List Bool) (hl : v.length = u.length) (ha : a ≤ num v)
    (h : num v < num u) : Res F (Cov F ch a u) a u v = Cov F ch a v :=
  res_cov_aux F a u v [] ch hl ha h

theorem mem_cov (a U : ℕ) (k : K) : ∀ (us pre : List Bool) (ch : Bool → K), k ∈ cov F a U pre ch us →
    k = 0 ∨ ∃ p s, us = p ++ true :: s ∧ k = key F ch (p ++ [false])
  | [], _, _, h => by simp [cov] at h
  | b :: us, pre, ch, h => by
    rcases List.mem_cons.1 h with h | h
    · split_ifs at h with c
      exacts [.inr ⟨[], us, by simp [c.1], h⟩, .inl h]
    · refine (mem_cov a U k us _ _ h).imp_right fun ⟨p, s, e, h⟩ => ⟨b :: p, s, by simp [e], ?_⟩
      rw [h]; cases p <;> rfl
/-- Lemma 8(iv): a word of the cover is zero, or the key of a node whose interval lies below u -/
theorem mem_Cov (ch : Bool → K) (a : ℕ) (u : List Bool) (k : K) (h : k ∈ Cov F ch a u) :
    k = 0 ∨ ∃ v, v ≠ [] ∧ k = key F ch v ∧ ∀ t, (v ++ t).length = u.length → num (v ++ t) < num u :=
  (mem_cov F a _ k u [] ch h).imp_right fun ⟨p, s, e, h⟩ => ⟨_, by simp, h, fun t l => by
    simpa [e] using left_lt p t s (by simpa [e] using l)⟩

/-- the claim (ks, a, u) is true: N i is the set of values published in epoch i -/
def TrueOn (N : ℕ → Set K) (ks : List K) (a : ℕ) (u : List Bool) : Prop :=
  ∀ i : List Bool, i.length = u.length → a ≤ num i → num i < num u → val F ks u i ∉ N (num i)

/-- an extension of a true claim is true -/
theorem extension_true (N : ℕ → Set K) (ks : List K) (a : ℕ) (u v : List Bool) (l1 : ks.length = u.length)
    (l2 : v.length = u.length) (h : num v < num u) (child : TrueOn F N (Res F ks a u v) a v)
    (absent : TrueOn F N ks (num v) u) : TrueOn F N ks a u := by
  intro i l ha hu
  rcases lt_or_ge (num i) (num v) with hv | hv
  · rw [← val_Res F ks a u v i l1 l2 l ha hv h]; exact child i (l.trans l2.symm) ha hv
  · exact absent i l hv hu

/-- The window argument. A first release, at cutoff u, is accepted in epoch m and publishes its ν values there. A second
one of the same occurrence, created in epoch c, has cutoff v and comes in epoch m'. Then one of its values was published
by the first, in an epoch that is inside its window. -/
theorem second_release (N : ℕ → Set K) (ch : Bool → K) (ν u m' c a : ℕ) (m v : List Bool) (hl : m.length = v.length)
    (first : u ≤ num m ∧ num m < u + ν)
    (published : ∀ i : List Bool, i.length = m.length → u ≤ num i → num i < u + ν → key F ch i ∈ N (num m))
    (hc : c ≤ num m) (later : num m ≤ m') (second : num v ≤ m' ∧ m' < num v + ν)
    (child : num v ≤ c ∨ a ≤ c ∧ TrueOn F N (Cov F ch a v) a v) :
    num v ≤ num m ∧ num m < num v + ν ∧ key F ch m ∈ N (num m) ∧ m' < num m + ν := by
  have p := published m rfl first.1 first.2
  have : num v ≤ num m := by
    by_contra hv
    rcases child with h | ⟨ha, t⟩
    · omega
    · exact t m hl (by omega) (by omega) (by rwa [val_Cov F ch a v m hl (by omega) (by omega)])
  exact ⟨this, by omega, p, by omega⟩

section ledger
open LedgerPaths
variable [LT K] {h h' : Tag → K × K × K → K} {d d₀ μ : ℕ} {E : Type*}

/-- The leaves of an epoch tree are gaps of the set N. The hash h' has gap for (lf,1) and (set,l) for (nd,l), and a
padding leaf is the empty gap from 0 to 0. -/
def Gaps (N : Set K) (t : Tr (Words K) 0 d) : Prop :=
  ∀ a ∈ t.slots, ∃ x x', a = (x, [(x', 0)]) ∧ ∀ y ∈ N, ¬ (x < y ∧ y < x')
/-- an absence witness for y under the root of t -/
def Absence (h' : Tag → K × K × K → K) (t : Tr (Words K) 0 d) (y x x' : K) (p : List (Step K)) : Prop :=
  x < y ∧ y < x' ∧ p.length = d ∧ climb h' (leaf h' (x, [(x', 0)])) p = t.root h' (leaf h')

/-- from an absence witness to absence -/
theorem absent {N : Set K} {t : Tr (Words K) 0 d} (g : Gaps N t) {y x x' p} (w : Absence h' t y x x' p) :
    y ∉ N ∨ Collide h' (checkInputs h' (x, [(x', 0)]) p) (t.inputs h') := by
  refine (path h' _ t p w.2.2.1 (fun a ha => ?_) w.2.2.2).imp_left fun m hy => ?_
  · obtain ⟨_, _, rfl, -⟩ := g a ha; rfl
  · obtain ⟨_, _, e, n⟩ := g _ m
    cases e; exact n y hy ⟨w.1, w.2.1⟩

/-- every value of the claim from epoch a on has an absence witness whose path does not collide with the epoch tree -/
def Shown (h' : Tag → K × K × K → K) (S : ℕ → Tr (Words K) 0 d) (ks : List K) (a : ℕ) (u : List Bool) : Prop :=
  ∀ i : List Bool, i.length = u.length → a ≤ num i → num i < num u → ∃ x x' p,
    Absence h' (S (num i)) (val F ks u i) x x' p ∧ ¬ Collide h' (checkInputs h' (x, [(x', 0)]) p) ((S (num i)).inputs h')
/-- the predicate Φ of Section G, for the claim (ks, a, u) that a leaf encodes: a base claim or an extension -/
def Complies (h' : Tag → K × K × K → K) (S : ℕ → Tr (Words K) 0 d) (claim : Words K → List K × ℕ × List Bool)
    (z : Words K) (zs : List (Words K)) : Prop :=
  let (ks, a, u) := claim z
  ks.length = u.length ∧ (zs = [] ∧ Shown F h' S ks a u ∨ ∃ y v, zs = [y] ∧ v.length = u.length ∧ num v < num u ∧
    claim y = (Res F ks a u v, a, v) ∧ Shown F h' S ks (num v) u)

variable {N : ℕ → Set K} {S : ℕ → Tr (Words K) 0 d} {claim : Words K → List K × ℕ × List Bool}
  {L : Ledger h E d₀ μ} {height : E → ℕ}

/-- every claim in a derivation is true -/
theorem derived_true (g : ∀ i, Gaps (N i) (S i)) {e z} (der : L.Der (fun _ => Complies F h' S claim) height e z) :
    TrueOn F N (claim z).1 (claim z).2.1 (claim z).2.2 := by
  have sh : ∀ {ks a u}, Shown F h' S ks a u → TrueOn F N ks a u := fun s i l ha hu => by
    obtain ⟨x, x', p, w, n⟩ := s i l ha hu
    exact (absent (g _) w).resolve_right n
  induction der with
  | mk e z zs f _ c _ _ ih =>
    obtain ⟨l, ⟨-, s⟩ | ⟨y, v, rfl, lv, lt, cy, s⟩⟩ := c
    · exact sh s
    · exact extension_true F N _ _ _ v l lv lt (by simpa [cy] using ih y (by simp)) (sh s)

/-- The deterministic part of Theorem 3: a second release of an occurrence, with no child or a derived one, repeats
inside its window a value that the first release published. -/
theorem double_spend (g : ∀ i, Gaps (N i) (S i)) (ch : Bool → K) (ν u m' c a : ℕ) (m v : List Bool)
    (hl : m.length = v.length) (first : u ≤ num m ∧ num m < u + ν)
    (published : ∀ i : List Bool, i.length = m.length → u ≤ num i → num i < u + ν → key F ch i ∈ N (num m))
    (hc : c ≤ num m) (later : num m ≤ m') (second : num v ≤ m' ∧ m' < num v + ν)
    (child : num v ≤ c ∨ a ≤ c ∧ ∃ e z, L.Der (fun _ => Complies F h' S claim) height e z ∧
      claim z = (Cov F ch a v, a, v)) :
    num v ≤ num m ∧ num m < num v + ν ∧ key F ch m ∈ N (num m) ∧ m' < num m + ν :=
  second_release F N ch ν u m' c a m v hl first published hc later second
    (child.imp_right fun ⟨ha, _, _, der, e⟩ => ⟨ha, by simpa [e] using derived_true F g der⟩)

/-- An instance on bytes, with two epochs. The value 100 was published, and the predicate holds for a claim whose value
for epoch 0 is 50, but not for one whose value is 100. -/
theorem byte_claim (F : Fin 256 → Bool → Fin 256) :
    let t : Tr (Words (Fin 256)) 0 1 := .node (.slot (0, [(100, 0)])) (.slot (100, [(255, 0)])) (.slot (0, [(0, 0)]))
    let Φ := fun y => Complies F hByte (fun _ => t) (fun z => ([z.1], 0, [true])) (y, []) []
    Gaps {100} t ∧ Φ 50 ∧ ¬ Φ 100 := by
  intro t Φ
  have g : Gaps {100} t := by
    simp only [Gaps, t, Tr.slots, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> exact ⟨_, _, rfl, by simp⟩
  refine ⟨g, ⟨rfl, .inl ⟨rfl, ?_⟩⟩, ?_⟩
  · rintro (_ | ⟨_ | _, _ | _⟩) l _ lt <;> simp [num] at l lt
    refine ⟨0, 100, [(0, 98, 1)], by simp only [Absence, val, desc]; decide +kernel, ?_⟩
    rw [collide_iff]; decide +kernel
  · rintro ⟨-, ⟨-, s⟩ | ⟨_, _, e, -⟩⟩
    · obtain ⟨x, x', p, w, n⟩ := s [false] rfl le_rfl (by simp [num])
      exact (absent g w).resolve_right n rfl
    · cases e
end ledger

/-- The condition a ≤ c is needed: if the only values were published in epoch 3, then the claim for [4, 6) is true, and
epoch 3 is outside the window of a release at cutoff 6. -/
theorem late_start (ch : Bool → K) :
    TrueOn F (fun i => if i = 3 then Set.univ else ∅) (Cov F ch 4 [true, true, false]) 4 [true, true, false] :=
  fun i _ ha _ => by simp [show num i ≠ 3 by omega]

/-- the example of eight epochs: keys are the nodes' own names, and the cover of [0, 6) is the nodes 0 and 10 -/
example : Cov (K := ℕ) (fun k b => 2 * k + b.toNat) (fun b => 2 + b.toNat) 0 [true, true, false] = [0b10, 0b110, 0] := by
  have h1 : Meets 0 6 [] 2 := ⟨[false, false], rfl, by simp [num]⟩
  have h2 : Meets 0 6 [true] 1 := ⟨[false], rfl, by simp [num]⟩
  simp [Cov, cov, num, h1, h2]

end HashProofs.NullifierCovers
#print axioms HashProofs.NullifierCovers.val_Cov
#print axioms HashProofs.NullifierCovers.val_Res
#print axioms HashProofs.NullifierCovers.Res_Cov
#print axioms HashProofs.NullifierCovers.mem_Cov
#print axioms HashProofs.NullifierCovers.extension_true
#print axioms HashProofs.NullifierCovers.second_release
#print axioms HashProofs.NullifierCovers.absent
#print axioms HashProofs.NullifierCovers.derived_true
#print axioms HashProofs.NullifierCovers.double_spend
#print axioms HashProofs.NullifierCovers.byte_claim
