/- Receipts: a block records salted digests of chains of words, and a later proof may take words from a recorded chain. The main result is `grounding`.
   Tags: 0 span, 1 and 5 anchor, 2 item (words, chains and statements alike), 3 node, 4 park, 6 and 7 cm, 8 mint,
   9 nf, 10 pad, 11 cell. Paths are listed top first. -/
namespace ChainReceipts
variable {W : Type}

/-- Clean-list reading: tagged hashes, injective across tags, never 0. idw h j is the marked id word. -/
structure Hs (W : Type) where
  zero : W
  H : Nat → W → W → W
  idw : Nat → Nat → W
  inj : ∀ {t t' a b a' b'}, H t a b = H t' a' b' → t = t' ∧ a = a' ∧ b = b'
  nz : ∀ {t a b}, H t a b ≠ zero

variable (K : Hs W)

def step (t : Nat) (x : W) (e : Bool × W) : W := if e.1 then K.H t e.2 x else K.H t x e.2
def climb (t : Nat) (x : W) : List (Bool × W) → W
  | [] => x
  | e :: p => step K t (climb t x p) e
/-- the place that a path's bits name -/
def idx : List (Bool × W) → Nat
  | [] => 0
  | e :: p => (if e.1 then 2^p.length else 0) + idx p

def root (t : Nat) : Nat → List W → W
  | _, [] => K.zero
  | 0, x :: _ => x
  | d+1, x :: l => K.H t (root t d ((x :: l).take (2^d))) (root t d ((x :: l).drop (2^d)))

theorem step_inv {t t' x a b} {e : Bool × W} (h : step K t x e = K.H t' a b) :
    (e.1 = true ∧ x = b) ∨ (e.1 = false ∧ x = a) := by
  unfold step at h
  split at h
  · next hb => exact Or.inl ⟨hb, (K.inj h).2.2⟩
  · next hb => exact Or.inr ⟨by simpa using hb, (K.inj h).2.1⟩

theorem step_nz {t x} {e : Bool × W} : step K t x e ≠ K.zero := by
  unfold step; split <;> exact K.nz

theorem climb_zero {t x} : ∀ {p : List (Bool × W)}, climb K t x p = K.zero → x = K.zero
  | [], h => h
  | _ :: _, h => absurd h (step_nz K)

theorem root_get {t x} : ∀ (p : List (Bool × W)) (l : List W), climb K t x p = root K t p.length l →
    x = K.zero ∨ l[idx p]? = some x
  | p, [], h => Or.inl (climb_zero K (by rw [h]; unfold root; rfl))
  | [], y :: _, h => Or.inr (by have : x = y := h; simp [idx, this])
  | e :: p, y :: l, h => by
    have h' : step K t (climb K t x p) e = K.H t (root K t p.length ((y :: l).take (2^p.length)))
        (root K t p.length ((y :: l).drop (2^p.length))) := h
    rcases step_inv K h' with ⟨hb, hx⟩ | ⟨hb, hx⟩
    · refine (root_get p _ hx).imp id fun g => ?_
      rw [List.getElem?_drop] at g
      simpa [idx, hb] using g
    · refine (root_get p _ hx).imp id fun g => ?_
      rw [List.getElem?_take] at g
      split at g
      · simpa [idx, hb] using g
      · cases g

theorem root_mem {t x d} {p : List (Bool × W)} {l : List W} (hl : p.length = d)
    (h : climb K t x p = root K t d l) : x = K.zero ∨ x ∈ l :=
  (root_get K p l (hl ▸ h)).imp id List.mem_of_getElem?

/-- absorb words into a chain value, first word first -/
def fold (c : W) (u : List W) : W := u.foldl (K.H 2) c
def ch (l : List W) : W := fold K K.zero l
def fr (c : W) : List W → W
  | [] => c
  | w :: l => K.H 2 (fr c l) w
theorem fold_app (c : W) (a b : List W) : fold K c (a ++ b) = fold K (fold K c a) b := by
  simp [fold, List.foldl_append]
theorem fold_rev (c : W) : ∀ u : List W, fold K c u.reverse = fr K c u
  | [] => rfl
  | w :: u => by rw [List.reverse_cons, fold_app, fold_rev c u]; rfl
theorem fr_pre (c : W) : ∀ u l : List W, fr K c u = fr K K.zero l → u <+: l
  | [], _, _ => List.nil_prefix
  | _ :: _, [], h => absurd h K.nz
  | w :: u, w' :: l, h => by
    obtain ⟨_, h1, h2⟩ := K.inj h
    obtain ⟨t, ht⟩ := fr_pre c u l h1
    exact ⟨t, by rw [h2, ← ht]; rfl⟩
/-- SUFFIX LEMMA: a fold from ANY start that ends on ch l absorbed a suffix of l. -/
theorem suffix {c : W} {u l : List W} (h : fold K c u = ch K l) : u <:+ l := by
  have h' : fr K c u.reverse = fr K K.zero l.reverse := by
    rw [← fold_rev, ← fold_rev, List.reverse_reverse, List.reverse_reverse]; exact h
  exact List.reverse_prefix.mp (fr_pre K c _ _ h')
theorem ch_inj {l l' : List W} (h : ch K l = ch K l') : l = l' :=
  (suffix K h).eq_of_length (Nat.le_antisymm (suffix K h).length_le (suffix K h.symm).length_le)
/-- w is opened off the end of chain value c (pops of the merge and folds of the register) -/
def Pop (c w : W) : Prop := ∃ p u, fold K p u = c ∧ w ∈ u
theorem Pop.mem {l w} (h : Pop K (ch K l) w) : w ∈ l := by
  obtain ⟨_, _, e, m⟩ := h
  exact (suffix K e).subset m
theorem Pop.zero {w} (h : Pop K K.zero w) : False := by
  have : w ∈ ([] : List W) := Pop.mem K (l := []) h
  cases this

/-- a slot of the register -/
structure Sl (W : Type) where
  m : Bool
  t : Bool
  j : Nat
  w : W
  skip : List W
  a : W
def upd (r : Nat → W) (s : Sl W) : Nat → W :=
  fun i => if s.m = true ∧ s.j = i then fold K (r i) (s.w :: s.skip) else r i
def run (r : Nat → W) (ss : List (Sl W)) : Nat → W := ss.foldl (upd K) r
def ab (i : Nat) : List (Sl W) → List W
  | [] => []
  | s :: ss => (if s.m = true ∧ s.j = i then s.w :: s.skip else []) ++ ab i ss
def out (ss : List (Sl W)) : List W := (ss.filter (·.t)).map (·.w)
theorem run_eq (i : Nat) : ∀ (ss : List (Sl W)) (r : Nat → W), run K r ss i = fold K (r i) (ab i ss)
  | [], _ => rfl
  | s :: ss, r => by
    have := run_eq i ss (upd K r s)
    show run K (upd K r s) ss i = _
    rw [this, ab, fold_app]
    unfold upd
    split <;> rfl
theorem ab_mem {s : Sl W} (hm : s.m = true) : ∀ {ss : List (Sl W)}, s ∈ ss → s.w ∈ ab s.j ss
  | s' :: ss, h => by
    rw [ab]
    rcases List.mem_cons.mp h with e | h
    · subst e; simp [hm]
    · exact List.mem_append_right _ (ab_mem hm h)

def cm (k psi v : W) : W := K.H 6 k (K.H 7 psi v)
def mint (id : W) : W := K.H 8 id K.zero
def ancRoot (rt r s : W) : W := K.H 1 rt (K.H 5 r s)

/-- What validators compute. Body leaves are ANY wire words; Ds i are the salted chain digests that key block i's marked mints. -/
structure Ledger (d dI dH : Nat) where
  anchor : Nat → W
  rest : Nat → W
  span : Nat → W
  leaves : Nat → List W
  body : Nat → List W
  mined : Nat → List W
  Ds : Nat → List W
  old : Nat → List Nat
  cur : Nat → List Nat
  old_lt : ∀ l i, i ∈ old l → i < l
  cur_lt : ∀ l i, i ∈ cur l → i < l
  span_eq : ∀ l, span l = K.zero ∨ span l = K.H 0 (root K 0 d ((old l).map anchor)) (root K 0 d ((cur l).map anchor))
  anchor_eq : ∀ l, anchor l = ancRoot K (root K 3 dH ((List.range l).map fun i => root K 3 dI (leaves i))) (rest l) (span l)
  leaves_mem : ∀ i x, x ∈ leaves i → x ∈ body i ∨
    (∃ id k v, (∀ h j, id ≠ K.idw h j) ∧ x = cm K k (mint K id) v) ∨
    (∃ j D, D ∈ Ds i ∧ x = cm K D (mint K (K.idw i j)) K.zero)

variable (d dI dH k : Nat) (Leaf : W → W → Prop)

def Opens (a : W) : Prop := ∃ rt r s, a = ancRoot K rt r s
def Near (a anc : W) : Prop :=
  a = anc ∨ ∃ rt r s p, anc = ancRoot K rt r s ∧ p.length = d+1 ∧ climb K 0 a p = s
/-- A port: idle, or the marked zero mint on D climbs to rt. -/
def Port (anc T : W) : Prop :=
  T = K.zero ∨ ∃ rt r s salt id p q, anc = ancRoot K rt r s ∧ p.length = dI ∧ q.length = dH ∧
    (∃ h j, id = K.idw h j) ∧
    climb K 3 (climb K 3 (cm K (K.H 4 salt T) (mint K id) K.zero) p) q = rt
def Base (anc : W) (l : List W) : Prop :=
  ∃ (ss : List (Sl W)) (r c : Nat → W), (∀ j, j < k → Port K dI dH anc (c j)) ∧
    (∀ j, j < k → run K r ss j = c j) ∧
    (∀ s ∈ ss, s.j < k ∧ s.skip.length ≤ 13 ∧ (s.m = false → s.t = true → Near K d s.a anc ∧ Leaf s.w s.a)) ∧
    l = out ss
inductive Node : W → List W → Prop
  | base {anc l} : Opens K anc → Base K d dI dH k Leaf anc l → Node anc l
  | merge {anc l a0 l0 a1 l1} : Opens K anc → Node a0 l0 → Node a1 l1 → Near K d a0 anc → Near K d a1 anc →
      (∀ w ∈ l, Pop K (ch K l0) w ∨ Pop K (ch K l1) w) → Node anc l
/-- the cap rank states its salted chain -/
def Cap (N : W) : Prop := ∃ a l s, Node K d dI dH k Leaf a l ∧ N = K.H 2 (K.H 4 s (ch K l)) a
/-- a child of the final merge node: D opens to c; idle means c = 0 -/
def Child (anc D c : W) : Prop := (∃ s, D = K.H 4 s c) ∧
  (c = K.zero ∨ ∃ a, Near K d a anc ∧ Cap K d dI dH k Leaf (K.H 2 D a))
def Top (N : W) : Prop :=
  ∃ anc mined D0 c0 D1 c1, Child K d dI dH k Leaf anc D0 c0 ∧ Child K d dI dH k Leaf anc D1 c1 ∧
    (∀ w ∈ mined, Pop K c0 w ∨ Pop K c1 w) ∧ N = K.H 2 (ch K (mined ++ [D0, D1])) anc

variable {d dI dH} (L : Ledger K d dI dH)

def Good (h : Nat) (w : W) : Prop := ∃ j, j ≤ h ∧ Leaf w (L.anchor j)
theorem Good.mono {h h' w} (hh : h ≤ h') (g : Good K Leaf L h w) : Good K Leaf L h' w :=
  let ⟨j, hj, hl⟩ := g; ⟨j, Nat.le_trans hj hh, hl⟩

/-- Body leaves are nullifiers, or cm words whose psi is a pad or a cell word. -/
def Typed (i : Nat) : Prop := ∀ x ∈ L.body i, (∃ u v, x = K.H 9 u v) ∨
  ∃ k u u' v, x = cm K k (K.H 10 u u') v ∨ x = cm K k (K.H 11 u u') v

theorem near_true {a l} (ho : Opens K a) (hn : Near K d a (L.anchor l)) : ∃ j, j ≤ l ∧ a = L.anchor j := by
  rcases hn with h | ⟨rt, r, s, p, ha, hl, hc⟩
  · exact ⟨l, Nat.le_refl _, h⟩
  · obtain ⟨rt', r', s', ho⟩ := ho
    have nz : a ≠ K.zero := fun z => K.nz (ho.symm.trans z)
    have hs : s = L.span l := (K.inj (K.inj (ha.symm.trans (L.anchor_eq l))).2.2).2.2
    rcases L.span_eq l with e | e
    · exact absurd (climb_zero K (hc.trans (hs.trans e))) nz
    · cases p with
      | nil => cases hl
      | cons x p =>
        have hd : p.length = d := by simpa using hl
        rcases step_inv K (show step K 0 (climb K 0 a p) x = K.H 0 _ _ from hc.trans (hs.trans e)) with ⟨_, hx⟩ | ⟨_, hx⟩
        · rcases root_mem K hd hx with z | m
          · exact absurd z nz
          · obtain ⟨i, hi, e⟩ := List.mem_map.mp m
            exact ⟨i, Nat.le_of_lt (L.cur_lt l i hi), e.symm⟩
        · rcases root_mem K hd hx with z | m
          · exact absurd z nz
          · obtain ⟨i, hi, e⟩ := List.mem_map.mp m
            exact ⟨i, Nat.le_of_lt (L.old_lt l i hi), e.symm⟩

/-- A live port names a D filed by an earlier block, if those blocks' leaves are typed. -/
theorem port_true {l T} (ty : ∀ i, i < l → Typed K L i) (hp : Port K dI dH (L.anchor l) T) :
    T = K.zero ∨ ∃ i salt, i < l ∧ K.H 4 salt T ∈ L.Ds i := by
  rcases hp with h | ⟨rt, r, s, salt, id, p, q, ha, hp, hq, hm, hc⟩
  · exact Or.inl h
  · right
    have hr := (K.inj (ha.symm.trans (L.anchor_eq l))).2.1
    rcases root_get K q ((List.range l).map fun i => root K 3 dI (L.leaves i)) (by rw [hq]; exact hc.trans hr) with z | g
    · exact absurd (climb_zero K z) K.nz
    · rw [List.getElem?_map] at g
      have hlt : idx q < l := by
        apply Classical.byContradiction; intro hn
        rw [List.getElem?_eq_none (by simp; omega)] at g; cases g
      rw [List.getElem?_range hlt] at g
      have g' : climb K 3 (cm K (K.H 4 salt T) (mint K id) K.zero) p = root K 3 dI (L.leaves (idx q)) :=
        (Option.some.inj g).symm
      rcases root_mem K hp g' with z | m
      · exact absurd z K.nz
      · rcases L.leaves_mem _ _ m with hb | ⟨id', k, v, un, e⟩ | ⟨j, D, hD, e⟩
        · rcases ty _ hlt _ hb with ⟨u, v, e⟩ | ⟨k, u, u', v, e | e⟩
          · have := (K.inj e).1; omega
          · have := (K.inj (K.inj (K.inj e).2.2).2.1).1; omega
          · have := (K.inj (K.inj (K.inj e).2.2).2.1).1; omega
        · obtain ⟨h, j, hm⟩ := hm
          have := (K.inj (K.inj (K.inj e).2.2).2.1).2.1
          exact absurd (this.symm.trans hm) (un _ _)
        · exact ⟨idx q, salt, hlt, (K.inj e).2.1 ▸ hD⟩

/-- a slot under m opens its word off the picked port's chain -/
theorem slot_pop {ss : List (Sl W)} {r : Nat → W} {s c} (hs : s ∈ ss) (hm : s.m = true) (he : run K r ss s.j = c) :
    Pop K c s.w := ⟨r s.j, ab s.j ss, (run_eq K _ _ _).symm.trans he, ab_mem hm hs⟩
/-- an idle port (chain 0) is picked by no slot -/
theorem idle_unpicked {ss : List (Sl W)} {r : Nat → W} {j} (he : run K r ss j = K.zero) :
    ∀ s ∈ ss, s.m = true → s.j ≠ j := fun _ hs hm e => Pop.zero K (slot_pop K hs hm (e ▸ he))

def Sound (i : Nat) : Prop := Typed K L i ∧
  ∀ salt c w, K.H 4 salt c ∈ L.Ds i → Pop K c w → Good K Leaf L i w

theorem Node.opens {anc l} (h : Node K d dI dH k Leaf anc l) : Opens K anc := by
  cases h <;> assumption

theorem node_good (hL : ∀ w a, Leaf w a → Opens K a) {h} (ih : ∀ i, i < h → Sound K Leaf L i)
    {anc l} (hn : Node K d dI dH k Leaf anc l) :
    ∀ m, m ≤ h → anc = L.anchor m → ∀ w ∈ l, Good K Leaf L m w := by
  induction hn with
  | base _ hb =>
    intro m hm e w hw
    subst e
    obtain ⟨ss, r, c, hp, he, hs, hl⟩ := hb
    subst hl
    obtain ⟨s, hf, e⟩ := List.mem_map.mp hw
    obtain ⟨hin, ht⟩ := List.mem_filter.mp hf
    obtain ⟨hj, _, h0'⟩ := hs s hin
    subst e
    cases hmm : s.m with
    | false =>
      obtain ⟨hn, hl⟩ := h0' hmm ht
      obtain ⟨j, hj, e⟩ := near_true K L (hL _ _ hl) hn
      exact ⟨j, hj, e ▸ hl⟩
    | true =>
      have pp := slot_pop K hin hmm (he _ hj)
      rcases port_true K L (fun i hi => (ih i (by omega)).1) (hp _ hj) with z | ⟨i, salt, hi, hD⟩
      · exact (Pop.zero K (z ▸ pp)).elim
      · exact ((ih i (by omega)).2 salt _ _ hD pp).mono K Leaf L (Nat.le_of_lt hi)
  | merge _ n0 n1 g0 g1 hs i0 i1 =>
    intro m hm e w hw
    subst e
    obtain ⟨j0, hj0, e0⟩ := near_true K L (n0.opens K k Leaf) g0
    obtain ⟨j1, hj1, e1⟩ := near_true K L (n1.opens K k Leaf) g1
    rcases hs w hw with g | g
    · exact (i0 j0 (Nat.le_trans hj0 hm) e0 w g.mem).mono K Leaf L hj0
    · exact (i1 j1 (Nat.le_trans hj1 hm) e1 w g.mem).mono K Leaf L hj1

theorem child_good (hL : ∀ w a, Leaf w a → Opens K a) {h m D c} (ih : ∀ i, i < h → Sound K Leaf L i)
    (hm : m ≤ h) (hc : Child K d dI dH k Leaf (L.anchor m) D c) :
    ∀ salt c' w, D = K.H 4 salt c' → Pop K c' w → Good K Leaf L m w := by
  intro salt c' w e pp
  obtain ⟨⟨s, e0⟩, hc⟩ := hc
  have ec : c' = c := (K.inj (e.symm.trans e0)).2.2
  subst ec
  rcases hc with z | ⟨a, hn, a', l, s', nd, e1⟩
  · exact (Pop.zero K (z ▸ pp)).elim
  · obtain ⟨_, e2, e3⟩ := K.inj e1
    subst e3
    have e4 : c' = ch K l := (K.inj (e0.symm.trans e2)).2.2
    obtain ⟨j, hj, ej⟩ := near_true K L (nd.opens K k Leaf) hn
    exact (node_good K k Leaf L hL ih nd j (Nat.le_trans hj hm) ej w (Pop.mem K (e4 ▸ pp))).mono K Leaf L hj

/-- All blocks passed Check and decoded. -/
def Accepted : Prop := ∀ h,
  (∀ D ∈ L.Ds h, ∃ words D0 D1 m, m ≤ h ∧ (D = D0 ∨ D = D1) ∧
    Top K d dI dH k Leaf (K.H 2 (ch K (words ++ [D0, D1])) (L.anchor m))) ∧
  (∀ w ∈ L.mined h, ∃ words D0 D1 m, m ≤ h ∧ w ∈ words ∧
    Top K d dI dH k Leaf (K.H 2 (ch K (words ++ [D0, D1])) (L.anchor m)))
/-- witnesses of a block's words type its body leaves. -/
def Typing : Prop := ∀ i, (∀ w ∈ L.mined i, Good K Leaf L i w) → Typed K L i

theorem top_good (hL : ∀ w a, Leaf w a → Opens K a) {h m D0 D1 words} (ih : ∀ i, i < h → Sound K Leaf L i)
    (hm : m ≤ h) (ht : Top K d dI dH k Leaf (K.H 2 (ch K (words ++ [D0, D1])) (L.anchor m))) :
    (∀ w ∈ words, Good K Leaf L m w) ∧
    ∀ D, (D = D0 ∨ D = D1) → ∀ salt c w, D = K.H 4 salt c → Pop K c w → Good K Leaf L m w := by
  obtain ⟨anc, mined, E0, c0, E1, c1, h0c, h1c, hmi, e⟩ := ht
  obtain ⟨_, e1, e2⟩ := K.inj e
  subst e2
  obtain ⟨e3, e4⟩ := List.append_inj' (ch_inj K e1) rfl
  obtain ⟨e5, e6⟩ := List.cons.inj e4
  have e7 := (List.cons.inj e6).1
  subst e3; subst e5; subst e7
  have g0 := child_good K k Leaf L hL ih hm h0c
  have g1 := child_good K k Leaf L hL ih hm h1c
  refine ⟨fun w hw => ?_, fun D hD => ?_⟩
  · rcases hmi w hw with p | p
    · obtain ⟨s, es⟩ := h0c.1; exact g0 s c0 w es p
    · obtain ⟨s, es⟩ := h1c.1; exact g1 s c1 w es p
  · rcases hD with e | e <;> subst e
    · exact g0
    · exact g1

theorem all_sound (hL : ∀ w a, Leaf w a → Opens K a) (hT : Typing K Leaf L) (hA : Accepted K k Leaf L) :
    ∀ h, Sound K Leaf L h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    refine ⟨hT h fun w hw => ?_, fun salt c w hD pp => ?_⟩
    · obtain ⟨words, D0, D1, m, hm, hin, ht⟩ := (hA h).2 w hw
      exact ((top_good K k Leaf L hL ih hm ht).1 w hin).mono K Leaf L hm
    · obtain ⟨words, D0, D1, m, hm, hd, ht⟩ := (hA h).1 _ hD
      exact ((top_good K k Leaf L hL ih hm ht).2 _ hd salt c w rfl pp).mono K Leaf L hm

theorem node_sound (hL : ∀ w a, Leaf w a → Opens K a) (hT : Typing K Leaf L) (hA : Accepted K k Leaf L) {m l}
    (hn : Node K d dI dH k Leaf (L.anchor m) l) : ∀ w ∈ l, Good K Leaf L m w :=
  node_good K k Leaf L hL (fun i _ => all_sound K k Leaf L hL hT hA i) hn m (Nat.le_refl _) rfl

/-- GROUNDING: every word mined is leaf-true at an anchor held before its block. -/
theorem grounding (hL : ∀ w a, Leaf w a → Opens K a) (hT : Typing K Leaf L) (hA : Accepted K k Leaf L)
    {h} : ∀ w ∈ L.mined h, ∃ j, j ≤ h ∧ Leaf w (L.anchor j) := by
  intro w hw
  obtain ⟨words, D0, D1, m, hm, hin, ht⟩ := (hA h).2 w hw
  exact ((top_good K k Leaf L hL (fun i _ => all_sound K k Leaf L hL hT hA i) hm ht).1 w hin).mono K Leaf L hm

theorem opening_sound (hL : ∀ w a, Leaf w a → Opens K a) (hT : Typing K Leaf L) (hA : Accepted K k Leaf L)
    {i salt l} (hD : K.H 4 salt (ch K l) ∈ L.Ds i) : ∀ w ∈ l, Good K Leaf L i w :=
  fun w hw => (all_sound K k Leaf L hL hT hA i).2 salt _ w hD ⟨_, l, rfl, hw⟩

/-- FORCED: a live child's D is the word in the capped node's own statement, and it is on the wire. -/
theorem forced {anc words D0 D1 w} (ht : Top K d dI dH k Leaf (K.H 2 (ch K (words ++ [D0, D1])) anc))
    (hw : w ∈ words) : ∃ D a l s, (D = D0 ∨ D = D1) ∧ Node K d dI dH k Leaf a l ∧ D = K.H 4 s (ch K l) ∧ w ∈ l := by
  obtain ⟨anc', mined, E0, c0, E1, c1, h0c, h1c, hmi, e⟩ := ht
  obtain ⟨e3, e4⟩ := List.append_inj' (ch_inj K (K.inj e).2.1) rfl
  obtain ⟨e5, e6⟩ := List.cons.inj e4
  have e7 := (List.cons.inj e6).1
  subst e3; subst e5; subst e7
  have key : ∀ D c, Child K d dI dH k Leaf anc' D c → Pop K c w →
      ∃ a l s, Node K d dI dH k Leaf a l ∧ D = K.H 4 s (ch K l) ∧ w ∈ l := by
    rintro D c ⟨⟨s, e0⟩, z | ⟨a, _, a', l, s', nd, e1⟩⟩ pp
    · exact (Pop.zero K (z ▸ pp)).elim
    · have e2 := (K.inj e1).2.1
      have e4 : c = ch K l := (K.inj (e0.symm.trans e2)).2.2
      exact ⟨a', l, s', nd, e2, Pop.mem K (e4 ▸ pp)⟩
  rcases hmi w hw with p | p
  · obtain ⟨a, l, s, g⟩ := key _ _ h0c p; exact ⟨_, a, l, s, Or.inl rfl, g⟩
  · obtain ⟨a, l, s, g⟩ := key _ _ h1c p; exact ⟨_, a, l, s, Or.inr rfl, g⟩

theorem root_path {t x} : ∀ (n : Nat) (l : List W) (i : Nat), l[i]? = some x → i < 2^n →
    ∃ p : List (Bool × W), p.length = n ∧ idx p = i ∧ climb K t x p = root K t n l
  | _, [], _, h, _ => by simp at h
  | 0, y :: _, i, h, hi => by
    have : i = 0 := by simpa using hi
    subst this
    exact ⟨[], rfl, rfl, by simpa [climb, root] using h.symm⟩
  | n+1, y :: l, i, h, hi => by
    by_cases c : i < 2^n
    · obtain ⟨p, h1, h2, h3⟩ := root_path (t := t) n ((y :: l).take (2^n)) i (by rw [List.getElem?_take]; simpa [c] using h) c
      exact ⟨(false, root K t n ((y :: l).drop (2^n))) :: p, by simp [h1], by simp [idx, h2], by simp [climb, step, h3, root]⟩
    · obtain ⟨p, h1, h2, h3⟩ := root_path (t := t) n ((y :: l).drop (2^n)) (i - 2^n)
        (by rw [List.getElem?_drop]; have : 2^n + (i - 2^n) = i := by omega
            rw [this]; exact h) (by rw [Nat.pow_succ] at hi; omega)
      exact ⟨(true, root K t n ((y :: l).take (2^n))) :: p, by simp [h1], by simp [idx, h1, h2]; omega, by simp [climb, step, h3, root]⟩

/-- a marked mint fills a port at EVERY later anchor -/
theorem port_some {l i n hh j salt c} (hi : i < l) (hH : i < 2^dH) (hk : n < 2^dI)
    (hD : (L.leaves i)[n]? = some (cm K (K.H 4 salt c) (mint K (K.idw hh j)) K.zero)) :
    Port K dI dH (L.anchor l) c := by
  obtain ⟨p, p1, _, p2⟩ := root_path K (t := 3) dI _ n hD hk
  obtain ⟨q, q1, q2, q3⟩ := root_path K (t := 3) (x := root K 3 dI (L.leaves i)) dH
    ((List.range l).map fun i => root K 3 dI (L.leaves i)) i
    (by rw [List.getElem?_map, List.getElem?_range hi]; rfl) hH
  exact Or.inr ⟨_, _, _, salt, _, p, q, L.anchor_eq l, p1, q1, ⟨hh, j, rfl⟩, by rw [p2]; exact q3⟩

/-- any sublist, in order, takes at most |u| + |l|/14 slots; the head that is left goes into the free start -/
theorem plan (j : Nat) (z : W) {u l : List W} (h : u.Sublist l) : ∃ (pre : List W) (ss : List (Sl W)),
    l = pre ++ ab j ss ∧ out ss = u ∧ pre.length ≤ 13 ∧ 14 * ss.length + pre.length ≤ 14 * u.length + l.length ∧
    ∀ s ∈ ss, s.m = true ∧ s.j = j ∧ s.skip.length ≤ 13 := by
  induction h
  · exact ⟨[], [], rfl, rfl, by simp, by simp, by simp⟩
  · rename_i a _ ih
    obtain ⟨pre, ss, e, o, hp, hc, hs⟩ := ih
    by_cases c : pre.length = 13
    · refine ⟨[], ⟨true, false, j, a, pre, z⟩ :: ss, by simp [ab, e], by simpa [out] using o, by simp, ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]; omega
      · intro s hs'; rcases List.mem_cons.mp hs' with r | r
        · subst r; exact ⟨rfl, rfl, hp⟩
        · exact hs s r
    · refine ⟨a :: pre, ss, by simp [e], o, ?_, ?_, hs⟩ <;> simp only [List.length_cons] <;> omega
  · rename_i a _ ih
    obtain ⟨pre, ss, e, o, hp, hc, hs⟩ := ih
    refine ⟨[], ⟨true, true, j, a, pre, z⟩ :: ss, by simp [ab, e], by simpa [out] using o, by simp, ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil]; omega
    · intro s hs'; rcases List.mem_cons.mp hs' with r | r
      · subst r; exact ⟨rfl, rfl, hp⟩
      · exact hs s r

/-- COMPLETENESS at B: any interleaving of leaf slots and folds whose words are suffixes of the ports' lists -/
theorem reground {anc} {ss : List (Sl W)} {ls pre : Nat → List W} (ho : Opens K anc)
    (hp : ∀ j, j < k → Port K dI dH anc (ch K (ls j))) (he : ∀ j, j < k → ls j = pre j ++ ab j ss)
    (hs : ∀ s ∈ ss, s.j < k ∧ s.skip.length ≤ 13 ∧ (s.m = false → s.t = true → Near K d s.a anc ∧ Leaf s.w s.a)) :
    Node K d dI dH k Leaf anc (out ss) :=
  .base ho ⟨ss, fun j => ch K (pre j), fun j => ch K (ls j), hp,
    fun j hj => by
      show run K _ ss j = ch K (ls j)
      rw [run_eq, he j hj]; exact (fold_app K _ _ _).symm, hs, rfl⟩

theorem ab_other {i j} (hij : j ≠ i) : ∀ {ss : List (Sl W)}, (∀ s ∈ ss, s.j = j) → ab i ss = []
  | [], _ => rfl
  | s :: ss, h => by
    have e := h s (List.mem_cons_self ..)
    rw [ab, ab_other hij fun s' m => h s' (List.mem_cons_of_mem _ m), if_neg (fun c => hij (e.symm.trans c.2))]; rfl

/-- one list: every sublist has a B at every later anchor, with no leaf -/
theorem reopen {m i n hh j salt} {u l : List W} (k0 : 0 < k) (hi : i < m) (hH : i < 2^dH) (hk : n < 2^dI)
    (hD : (L.leaves i)[n]? = some (cm K (K.H 4 salt (ch K l)) (mint K (K.idw hh j)) K.zero)) (h : u.Sublist l) :
    Node K d dI dH k Leaf (L.anchor m) u := by
  obtain ⟨pre, ss, e, o, _, _, hs⟩ := plan 0 K.zero h
  rw [← o]
  refine reground K k Leaf (ls := fun j => if j = 0 then l else []) (pre := fun j => if j = 0 then pre else [])
    ⟨_, _, _, L.anchor_eq m⟩ (fun j _ => ?_) (fun j _ => ?_) (fun s g => ?_)
  · by_cases c : j = 0
    · simp only [c, ite_true]; exact port_some K L hi hH hk hD
    · simp only [c, ite_false]; exact Or.inl rfl
  · by_cases c : j = 0
    · simp only [c, ite_true]; exact e
    · simp only [c, ite_false]; rw [ab_other (Ne.symm c) fun s g => (hs s g).2.1]; rfl
  · obtain ⟨a, b, c⟩ := hs s g
    exact ⟨b ▸ k0, c, fun f => by rw [a] at f; cases f⟩

/-- Typing is needed: an untyped leaf in marked form gives ANY word -/
theorem typing_needed {m i n hh j salt w} (k0 : 0 < k) (hi : i < m) (hH : i < 2^dH) (hk : n < 2^dI)
    (hD : (L.leaves i)[n]? = some (cm K (K.H 4 salt (ch K [w])) (mint K (K.idw hh j)) K.zero)) :
    Node K d dI dH k (fun _ _ => False) (L.anchor m) [w] :=
  reopen K k _ L k0 hi hH hk hD (List.Sublist.refl _)

/-- The suffix lemma for ANY function f, on a clean finite list that holds the calls of both folds (last word first). -/
def gr (f : W → W → W) (c : W) : List W → W
  | [] => c
  | w :: l => f (gr f c l) w
def calls (f : W → W → W) (c : W) : List W → List (W × W)
  | [] => []
  | w :: l => (gr f c l, w) :: calls f c l
def Clean (f : W → W → W) (z : W) (cs : List (W × W)) : Prop :=
  (∀ x ∈ cs, f x.1 x.2 ≠ z) ∧ ∀ x ∈ cs, ∀ y ∈ cs, f x.1 x.2 = f y.1 y.2 → x = y
theorem suffix_clean {f : W → W → W} {z c : W} {cs} (hc : Clean f z cs) : ∀ u l : List W,
    (∀ x ∈ calls f c u, x ∈ cs) → (∀ x ∈ calls f z l, x ∈ cs) → gr f c u = gr f z l → u <+: l
  | [], _, _, _, _ => List.nil_prefix
  | w :: u, [], h, _, e => absurd e (hc.1 (gr f c u, w) (h _ (List.mem_cons_self ..)))
  | w :: u, w' :: l, h, h', e => by
    have := hc.2 (gr f c u, w) (h _ (List.mem_cons_self ..)) (gr f z l, w') (h' _ (List.mem_cons_self ..)) e
    obtain ⟨h1, h2⟩ := Prod.mk.inj this
    obtain ⟨t, ht⟩ := suffix_clean hc u l (fun x m => h x (List.mem_cons_of_mem _ m))
      (fun x m => h' x (List.mem_cons_of_mem _ m)) h1
    exact ⟨t, by rw [h2, ← ht]; rfl⟩

inductive Tm | z | n (a b : Nat) | h (t : Nat) (a b : Tm)
def free : Hs Tm where
  zero := .z
  H := .h
  idw := .n
  inj := fun e => by cases e; exact ⟨rfl, rfl, rfl⟩
  nz := fun e => by cases e

/-! A closed instance: block 0 mines the word n 1 0 and posts the list that also held n 2 0; block 1 mines n 2 0 from that post. -/
def post : Tm := .h 4 .z (ch free [.n 1 0, .n 2 0])
def lv (i : Nat) : List Tm := if i = 0 then [cm free post (mint free (.n 0 0)) .z] else []
def an (l : Nat) : Tm := ancRoot free (root free 3 1 ((List.range l).map fun i => root free 3 1 (lv i))) .z .z
def two : Ledger free 1 1 1 where
  anchor := an
  rest _ := .z
  span _ := .z
  leaves := lv
  body _ := []
  mined h := if h = 0 then [.n 1 0] else if h = 1 then [.n 2 0] else []
  Ds h := if h = 0 then [post] else []
  old _ := []
  cur _ := []
  old_lt := nofun
  cur_lt := nofun
  span_eq _ := .inl rfl
  anchor_eq _ := rfl
  leaves_mem i x m := by
    unfold lv at m; split at m
    · next e => exact .inr (.inr ⟨0, post, by simp [e], by rw [List.mem_singleton.1 m, e]; rfl⟩)
    · cases m
def leaf (w a : Tm) : Prop := a = an 0 ∧ (w = .n 1 0 ∨ w = .n 2 0)
theorem top1 {a l w} (n : Node free 1 1 1 1 leaf a l) (p : Pop free (ch free l) w) : Top free 1 1 1 1 leaf (free.H 2 (ch free ([w] ++ [.h 4 .z (ch free l), .h 4 .z .z])) a) :=
  ⟨a, [w], _, _, _, .z, ⟨⟨_, rfl⟩, .inr ⟨a, .inl rfl, a, l, _, n, rfl⟩⟩, ⟨⟨_, rfl⟩, .inl rfl⟩, fun _ m => .inl (List.mem_singleton.1 m ▸ p), rfl⟩
theorem two_ok : (∀ w a, leaf w a → Opens free a) ∧ Typing free leaf two ∧ Accepted free 1 leaf two := by
  have n0 : Node free 1 1 1 1 leaf (an 0) [.n 1 0, .n 2 0] := .base ⟨_, _, _, rfl⟩ ⟨[⟨false, true, 0, .n 1 0, [], an 0⟩, ⟨false, true, 0, .n 2 0, [], an 0⟩], fun _ => .z, fun _ => .z, fun _ _ => .inl rfl, fun _ _ => rfl,
    by simp [Near, leaf], rfl⟩
  have t0 := top1 n0 ⟨.z, _, rfl, .head _⟩
  have t1 := top1 (reopen free 1 leaf two (m := 1) (i := 0) (n := 0) (hh := 0) (j := 0) (salt := .z) (u := [.n 2 0]) (l := [.n 1 0, .n 2 0]) (by decide) (by decide) (by decide) (by decide) rfl (.cons _ (.refl _))) ⟨.z, _, rfl, .head _⟩
  refine ⟨fun _ _ h => ⟨_, _, _, h.1⟩, fun _ _ _ => nofun, fun h => ⟨fun D m => ?_, fun w m => ?_⟩⟩
  · simp only [two] at m; split at m
    · exact ⟨_, _, _, 0, Nat.zero_le _, .inl (List.mem_singleton.1 m), t0⟩
    · cases m
  · simp only [two] at m; split at m
    · exact ⟨_, _, _, 0, Nat.zero_le _, m, t0⟩
    · split at m
      · next e => exact ⟨_, _, _, 1, Nat.le_of_eq e.symm, m, t1⟩
      · cases m

#print axioms two_ok
#print axioms suffix
#print axioms grounding
#print axioms node_sound
#print axioms opening_sound
#print axioms port_true
#print axioms idle_unpicked
#print axioms forced
#print axioms plan
#print axioms reground
#print axioms reopen
#print axioms typing_needed
#print axioms suffix_clean
end ChainReceipts
