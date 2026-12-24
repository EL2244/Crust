import Consensus.Frazil.Proof.Registration
/-! # Terms for `Registers`

The hash is an injective pairing, and a signature is a fixed function of owner key and fields. Keys of the first kind
are even and keys of the second kind are odd. Identity i has the owner key 100 + i, the keys 1000 + 2i and 1001 + 2i among
the voters, 2000 + 2i and 2001 + 2i in the next committee, and draws 3000 + 2i and 3001 + 2i for the open number 3. -/
namespace Consensus.Frazil.Registration.Witness

def pairing (x : Input) : Str := Nat.pair x.1 (Nat.pair x.2.1 (Nat.pair x.2.2.1 x.2.2.2))
theorem pairing_inj : Function.Injective pairing := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ e
  simpa [pairing, Nat.pair_eq_pair] using e
def sign (owner setting number id h₀ h₁ : Str) : Str := owner + 3 * setting + 5 * number + 7 * id + 11 * h₀ + 13 * h₁
/-- A change names a newcomer, which takes the place of the identity that is N lower. -/
def rules (N term closing : ℕ) (hash : Input → Str) : Rules where
  setting := 9
  term := term
  closing := closing
  hash := hash
  verify o p := p.sig = sign o p.setting p.number p.id p.hash₀ p.hash₁
  form b k := k % 2 = b.toNat
  apply c ids := ids.map fun i => if i + N = c then c else i
  committee l := l.length = N ∧ (l.map (·.id)).Nodup
def start (N : ℕ) : State :=
  ⟨0, 0, 1, (List.range N).map fun i => ⟨i, some (1000 + 2 * i, 1001 + 2 * i)⟩,
    (List.range N).map fun i => ⟨i, some (2000 + 2 * i, 2001 + 2 * i)⟩, (List.range N).map fun i => (i, 100 + i, 0), [], [], []⟩
/-- A post of identity i on two keys, signed under its owner key. -/
def post (hash : Input → Str) (number i k₀ k₁ : Str) : Item :=
  let h₀ := hash (9, number, i, k₀); let h₁ := hash (9, number, i, k₁)
  .post ⟨9, number, i, h₀, h₁, sign (100 + i) 9 number i h₀ h₁⟩
def shows (i k₀ k₁ : Str) : Block := [.showing ⟨i, false, k₀⟩, .showing ⟨i, true, k₁⟩]
def honest (i : ℕ) : Honest := ⟨i, 100 + i, fun b => 3000 + 2 * i + b.toNat⟩

def posts (l : List Item) : List Post := l.filterMap fun | .post p => some p | _ => none
theorem mem_posts {l : List Item} {p : Post} (h : .post p ∈ l) : p ∈ posts l := List.mem_filterMap.2 ⟨_, h, rfl⟩
instance (R s v p) : Decidable (Signed R s v p) := by unfold Signed; infer_instance
instance (s : State) : Decidable s.Fresh := by unfold State.Fresh; infer_instance
/-- The fields of Path, in a form that can be computed. -/
def pathB (R : Rules) (s : State) (v : Honest) (early late : List Block) : Bool :=
  s.Fresh ∧ ((early ++ late).length ≤ R.term ∧ 0 < R.term) ∧ (late = [] ∨ ∃ q ∈ (run R s early).posts, q.1.id = v.id) ∧
    (∀ o ∈ (run R s (early ++ late)).owners, o.1 = v.id → o.2.1 = v.owner)
def unforgedB (R : Rules) (s : State) (v : Honest) (path : List Block) : Bool := ∀ p ∈ posts path.flatten,
  p.setting = R.setting → p.number = s.opens → p.id = v.id → R.verify v.owner p → Signed R s v p
theorem path_of {R s v early late} (h : pathB R s v early late) (u : unforgedB R s v (early ++ late)) :
    Path R s v early late := by
  obtain ⟨a, b, c, d⟩ := of_decide_eq_true h
  exact ⟨a, b, c, d, fun p hp => of_decide_eq_true u p (mem_posts hp)⟩
/-- Under the pairing all inputs may count as called, and the list holds those that came early. -/
def metB (early : List Block) (before : List Input) : Bool :=
  ∀ p ∈ posts early.flatten, ∀ b, ∃ x ∈ before, pairing x = p.hash b
def unknownB (R : Rules) (s : State) (v : Honest) (before : List Input) : Bool :=
  (∀ x ∈ before, ∀ b, x.2.2.2 = v.key b → x = own R s v b) ∧ ∀ l ∈ s.voters ++ s.next, ∀ b, ¬ l.Shows (v.key b)
theorem noMeeting_of {early before} (m : metB early before) : ∀ x ∈ (Set.univ : Set Input), x ∉ {x | x ∈ before} →
    ∀ p, .post p ∈ early.flatten → ∀ b, pairing x ≠ p.hash b := fun x _ hx p hp b e => by
  obtain ⟨y, hy, e'⟩ := of_decide_eq_true m p (mem_posts hp) b
  exact hx (pairing_inj (e'.trans e.symm) ▸ hy)
theorem calls_of {N term closing s v early late before}
    (f : (∀ b, (rules N term closing pairing).form b (v.key b)) ∧ v.key false ≠ v.key true) (m : metB early before)
    (u : unknownB (rules N term closing pairing) s v before) :
    Calls (rules N term closing pairing) s v early late {x | x ∈ before} .univ :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ e => pairing_inj e, f, fun p hp _ x hx _ hb => noMeeting_of m x hx hb p hp,
    show (∀ x ∈ before, _) ∧ _ from of_decide_eq_true u⟩

/-! ## A term among 25 -/

def large := rules 25 4000 100 pairing
/-- Seventeen identities post in the first block, which also lists two newcomers. Four cheaters post keys of their own. -/
def largeEarly : List Block :=
  [(List.range 17).map (fun i => post pairing 3 i (3000 + 2 * i) (3001 + 2 * i)) ++ [.listing 47 147, .listing 48 148] ++
    [17, 18, 19, 20].map fun i => post pairing 3 i (3000 + 2 * i) (3001 + 2 * i)]
/-- One cheater posts on a key of identity 0 and shows it first, one on a key of a voter, and one replays the post of
identity 0. Identities 0 to 19 show. Identity 20 and the second newcomer show above the closing height. -/
def largeLate : List Block :=
  [[post pairing 3 21 3000 3043, post pairing 3 24 1000 3049, post pairing 3 0 3000 3001, post pairing 3 47 3094 3095,
      post pairing 3 48 3096 3097],
    shows 21 3000 3043 ++ shows 24 1000 3049,
    (List.range 20).flatMap (fun i => shows i (3000 + 2 * i) (3001 + 2 * i)) ++ shows 47 3094 3095 ++
      [.change 47, .change 48]] ++ List.replicate 3896 [] ++ [shows 20 3040 3041 ++ shows 48 3096 3097] ++
    List.replicate 99 []
def largeBefore : List Input := (List.range 21).flatMap fun i => [(9, 3, i, 3000 + 2 * i), (9, 3, i, 3001 + 2 * i)]

set_option maxRecDepth 1000000 in
/-- Witness: among 25, in a term of 4,000 heights with the closing height 100 below the turn, a path with a copied key, a
key of a voter, a replayed post, late showings and two changes meets all premises of `Registers`. The turn names twenty
sitting lines and one newcomer with their keys, and four fillers. -/
theorem met : Path large (start 25) (honest 0) largeEarly largeLate ∧
    Calls large (start 25) (honest 0) largeEarly largeLate {x | x ∈ largeBefore} .univ ∧
    (largeEarly ++ largeLate).length = large.term ∧ Distinct large (start 25) ∧
    (run large (start 25) (largeEarly ++ largeLate)).next =
      (List.range 20).map (fun i => ⟨i, some (3000 + 2 * i, 3001 + 2 * i)⟩) ++
        [⟨20, none⟩, ⟨21, none⟩, ⟨47, some (3094, 3095)⟩, ⟨23, none⟩, ⟨24, none⟩] :=
  ⟨path_of (by decide +kernel) (by decide +kernel), calls_of (by decide) (by decide +kernel) (by decide +kernel),
    by decide +kernel, ⟨by decide +kernel, fun _ h => (of_decide_eq_true h).2⟩, by decide +kernel⟩

/-! ## Controls among four, in terms of six heights -/

def small := rules 4 6 2 pairing
def pad (path : List Block) : List Block := path ++ List.replicate (5 - path.length) []

/-- Control: if another party hashes a key before the post is final, it posts first, and its line holds this key, while the
other premises of `Registers` hold. -/
theorem knownEarly : ∃ (early late : List Block) (before : List Input), Path small (start 4) (honest 0) early late ∧
    (∀ x ∈ (Set.univ : Set Input), x ∉ {x | x ∈ before} → ∀ p, .post p ∈ early.flatten → ∀ b, small.hash x ≠ p.hash b) ∧
    Function.Injective small.hash ∧ ¬ Served small (start 4) (honest 0) (early ++ late) :=
  ⟨[[post pairing 3 3 3000 3007, post pairing 3 0 3000 3001]], pad [shows 3 3000 3007, shows 0 3000 3001],
    [(9, 3, 3, 3000), (9, 3, 3, 3007), (9, 3, 0, 3000), (9, 3, 0, 3001)], path_of (by decide +kernel) (by decide +kernel),
    noMeeting_of (by decide +kernel), pairing_inj,
    fun h => h.others (by decide) ⟨3, some (3000, 3007)⟩ (by decide +kernel) (by decide) false (by decide)⟩

/-- Control: with a forged post the line of the identity holds other keys, while all premises on keys and calls hold. -/
theorem forged : ∃ (early late : List Block) (before : List Input), pathB small (start 4) (honest 0) early late ∧
    Calls small (start 4) (honest 0) early late {x | x ∈ before} .univ ∧
    ¬ Served small (start 4) (honest 0) (early ++ late) :=
  ⟨[[post pairing 3 0 3100 3101, post pairing 3 0 3000 3001]], pad [shows 0 3100 3101, shows 0 3000 3001],
    [(9, 3, 0, 3100), (9, 3, 0, 3101), (9, 3, 0, 3000), (9, 3, 0, 3001)], by decide +kernel,
    calls_of (by decide) (by decide +kernel) (by decide +kernel), fun h => by
      have := (h.ownLine (by decide) ⟨0, some (3100, 3101)⟩ (by decide +kernel) rfl).1
      revert this; decide⟩

/-- Control: if a block may hold a refused item, and the validator shows its keys on a copy of its post with a false signature,
which no block has taken, a cheater posts on a key before the true post, and its line holds this key. The other premises
of `Registers` hold. -/
theorem refusedPost : ∃ (early late : List Block) (before : List Input) (p : Post), .post p ∈ early.flatten ∧
    Signed small (start 4) (honest 0) p ∧ ¬ small.verify 100 p ∧ (run small (start 4) early).posts = [] ∧
    (early ++ late).length = small.term ∧ (∀ o ∈ (run small (start 4) (early ++ late)).owners, o.1 = 0 → o.2.1 = 100) ∧
    unforgedB small (start 4) (honest 0) (early ++ late) ∧ Calls small (start 4) (honest 0) early late {x | x ∈ before} .univ ∧
    ¬ Served small (start 4) (honest 0) (early ++ late) :=
  ⟨[[.post ⟨9, 3, 0, pairing (9, 3, 0, 3000), pairing (9, 3, 0, 3001), 0⟩]],
    pad [[post pairing 3 3 3000 3007, post pairing 3 0 3000 3001], shows 3 3000 3007, shows 0 3000 3001],
    [(9, 3, 0, 3000), (9, 3, 0, 3001)], _, List.mem_singleton_self _, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide, by decide +kernel, by decide +kernel,
    calls_of (by decide) (by decide +kernel) (by decide +kernel),
    fun h => h.others (by decide) ⟨3, some (3000, 3007)⟩ (by decide +kernel) (by decide) false (by decide)⟩

/-- A hash that does not read the identity. -/
def nameless (x : Input) : Str := pairing (x.1, x.2.1, 0, x.2.2.2)
/-- Control: if the hash does not read the identity, a cheater copies a hash from the post, posts it first with no knowledge of
the key, and its line holds this key. Each early hash is that of an early call, and no early call but the two for the post
holds a key of the identity. -/
theorem noName : ∃ (early late : List Block) (before : List Input),
    Path (rules 4 6 2 nameless) (start 4) (honest 0) early late ∧
    (∀ p ∈ posts early.flatten, ∀ b, ∃ x ∈ before, nameless x = p.hash b) ∧
    unknownB (rules 4 6 2 nameless) (start 4) (honest 0) before ∧
    ¬ Served (rules 4 6 2 nameless) (start 4) (honest 0) (early ++ late) :=
  ⟨[[post nameless 3 3 3000 3007, post nameless 3 0 3000 3001]], pad [shows 3 3000 3007, shows 0 3000 3001],
    [(9, 3, 0, 3000), (9, 3, 0, 3001), (9, 3, 3, 3007)], path_of (by decide +kernel) (by decide +kernel),
    by decide +kernel, by decide +kernel,
    fun h => h.others (by decide) ⟨3, some (3000, 3007)⟩ (by decide +kernel) (by decide) false (by decide)⟩

/-- Control: if a list with a repeated identity counts as a committee, one change puts the same two keys into two lines. -/
theorem twice : ∃ (R : Rules) (path : List Block), ((start 4).next.map (·.id)).Nodup ∧ path.length = R.term ∧
    (run R (start 4) path).next = [⟨0, some (3000, 3001)⟩, ⟨1, none⟩, ⟨2, none⟩, ⟨0, some (3000, 3001)⟩] :=
  ⟨{ small with apply := fun c ids => ids.take 3 ++ [c], committee := fun l => l.length = 4 },
    [post pairing 3 0 3000 3001] :: pad [shows 0 3000 3001, [.change 0]], by decide, by decide, by decide +kernel⟩

/-! ## Tests that are switched off -/

inductive Test | number | earlier | listed
  deriving DecidableEq
/-- The tests of a block, with one of them switched off or none. -/
def PassesBut (off : Option Test) (R : Rules) (s : State) : Item → Prop
  | .post p => p.setting = R.setting ∧ (off = some .number ∨ p.number = s.opens) ∧ (∀ q ∈ s.posts, q.1.id ≠ p.id) ∧
      ∃ o ∈ s.owners, o.1 = p.id ∧ o.2.2 < s.height ∧ R.verify o.2.1 p
  | .showing w => (∃ p ∈ s.posts, p.1.id = w.id ∧ p.2 < s.height ∧
        p.1.hash w.kind = R.hash (R.setting, p.1.number, w.id, w.key)) ∧
      (∀ t ∈ s.taken, ¬ (t.1.id = w.id ∧ t.1.kind = w.kind) ∧ t.1.key ≠ w.key) ∧ R.form w.kind w.key ∧
      (off = some .earlier ∨ ∀ q ∈ s.posts.takeWhile (·.1.id ≠ w.id), ∀ b, q.1.hash b ≠ mark R s q.1.id w.key) ∧
      (off = some .listed ∨ ∀ l ∈ s.voters ++ s.next, ¬ l.Shows w.key)
  | x => Passes R s x
instance (off R s) : (x : Item) → Decidable (PassesBut off R s x)
  | .listing .. | .post _ | .showing _ | .change _ => by unfold PassesBut; infer_instance
def takeBut (off : Option Test) (R : Rules) (s : State) (x : Item) : State :=
  if PassesBut off R s x then
    match x with
    | .listing id owner => { s with owners := s.owners ++ [(id, owner, s.height)] }
    | .post p => { s with posts := s.posts ++ [(p, s.height)] }
    | .showing w => { s with taken := s.taken ++ [(w, s.height)] }
    | .change c => { s with changes := s.changes ++ [(c, s.height)] }
  else s
/-- The next committee after one term under these tests. -/
def nextBut (off : Option Test) (R : Rules) (s : State) (path : List Block) : List Line :=
  formed R (path.foldl (fun s b => b.foldl (takeBut off R) { s with height := s.height + 1 }) s)

theorem takeBut_none {R : Rules} {s t : State} (hs : s.Fresh) {xs} (h : Reach R s xs t) (x : Item) :
    takeBut none R t x = take R t x := by
  have : PassesBut none R t x ↔ Passes R t x := by
    cases x with
    | showing w =>
      simp only [PassesBut, Passes, reduceCtorEq, false_or]
      refine and_congr_left fun _ => exists_congr fun p => and_congr_right fun hp => ?_
      rw [((h.kept hs).posts p hp).2.2.1, mark, h.grows.opens]
    | post p => simp only [PassesBut, Passes, reduceCtorEq, false_or]
    | _ => rfl
  simp only [takeBut, take, this]
  cases x <;> rfl

/-- With no test switched off, a whole term gives the next committee of the true rules. -/
theorem allTests (R : Rules) (s : State) (path : List Block) (hs : s.Fresh) (h0 : 0 < R.term)
    (hl : path.length = R.term) : nextBut none R s path = (run R s path).next := by
  rw [run_turn hs h0 hl]
  have inner : ∀ (a : List Item) {t xs}, Reach R s xs t → a.foldl (takeBut none R) t = a.foldl (take R) t := by
    intro a
    induction a with
    | nil => exact fun _ => rfl
    | cons x a ih => intro t xs h; rw [List.foldl_cons, List.foldl_cons, takeBut_none hs h, ih (h.take x)]
  have outer : ∀ (path : List Block) {t xs}, Reach R s xs t →
      path.foldl (fun s b => b.foldl (takeBut none R) { s with height := s.height + 1 }) t = flat R t path := by
    intro path
    induction path with
    | nil => exact fun _ => rfl
    | cons b path ih =>
      intro t xs h
      rw [List.foldl_cons, inner b h.bump]
      exact ih (h.trans (reach_within t b))
  exact congrArg (formed R) (outer path .start)

/-- Control: on a path that meets all premises of `Registers`, with no test for an earlier post on the key, a cheater that posts
and shows a key after it was shown gets it in its line, and the identity gets a filler. -/
theorem noEarlier : ∃ (early late : List Block) (before : List Input), Path small (start 4) (honest 0) early late ∧
    Calls small (start 4) (honest 0) early late {x | x ∈ before} .univ ∧
    ⟨0, some (3000, 3001)⟩ ∈ nextBut none small (start 4) (early ++ late) ∧
    ⟨0, none⟩ ∈ nextBut (some .earlier) small (start 4) (early ++ late) ∧
    ⟨3, some (3000, 3007)⟩ ∈ nextBut (some .earlier) small (start 4) (early ++ late) :=
  ⟨[[post pairing 3 0 3000 3001]], pad [[post pairing 3 3 3000 3007], shows 3 3000 3007, shows 0 3000 3001],
    [(9, 3, 0, 3000), (9, 3, 0, 3001)], path_of (by decide +kernel) (by decide +kernel),
    calls_of (by decide) (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Control: on a path that meets all premises of `Registers`, with no test of the number, a leader replays a post of the owner
for an older number with its keys, and the line of the identity holds these older keys. -/
theorem noNumber : ∃ (early late : List Block) (before : List Input), Path small (start 4) (honest 0) early late ∧
    Calls small (start 4) (honest 0) early late {x | x ∈ before} .univ ∧
    ⟨0, some (3000, 3001)⟩ ∈ nextBut none small (start 4) (early ++ late) ∧
    ⟨0, some (500, 501)⟩ ∈ nextBut (some .number) small (start 4) (early ++ late) :=
  ⟨[[post pairing 0 0 500 501, post pairing 3 0 3000 3001]], pad [shows 0 500 501, shows 0 3000 3001],
    [(9, 0, 0, 500), (9, 0, 0, 501), (9, 3, 0, 3000), (9, 3, 0, 3001)], path_of (by decide +kernel) (by decide +kernel),
    calls_of (by decide) (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- Control: with no test against the lists of the newest turn, a key of a line of the next committee stands again in the
list after it. -/
theorem noListed : ∃ path : List Block, path.length = small.term ∧ ⟨0, some (2000, 2001)⟩ ∈ (start 4).next ∧
    ⟨3, none⟩ ∈ nextBut none small (start 4) path ∧
    ⟨3, some (2000, 3007)⟩ ∈ nextBut (some .listed) small (start 4) path :=
  ⟨[post pairing 3 3 2000 3007] :: pad [shows 3 2000 3007], by decide, by decide, by decide +kernel, by decide +kernel⟩

end Consensus.Frazil.Registration.Witness
