import KeyMoves.Bytes.Proof.Access
import KeyMoves.Bytes.Proof.RunBase

/-! # Run keys, tags and salts -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
namespace Case
variable {X : Case F} {S : Term T → Prop} [Easy S] {u : Store F} {b : Book F} {p n l i : ℕ} {r r' : KeyMoves.Run (On T)} {K : Com (On T)}
omit [Easy S] in
theorem Gives.eq' {α : Type} {c c' : Code F α} {a Q} (h : X.Gives S u c a Q) (e : c' = c) : X.Gives S u c' a Q := e ▸ h
/-- The string of a run key. -/
def sumBits (X : Case F) : KeyMoves.Key (On T) → ℕ | .both x y => X.str (.key x) ^^^ X.str (.key y) | _ => 0
/-- Entries toward roles, and their readings. -/
abbrev Entries (X : Case F) (b : Book F) (end_ : Role → Role) (th : ℕ) (x x' : List (Role × Entry (On T))) : Prop :=
  List.Forall₂ (fun y y' => y'.1 = y.1 ∧ X.Stays b (·.entry X.G (X.G.Takes th (end_ y.1)) y.2) y'.2) x x'
theorem entries_plain {end_ th} {x : List (Role × Entry (On T))} (h : ∀ y ∈ x, y.2 = .empty ∨ ∃ v, y.2 = .vec v) : X.Entries b end_ th x x :=
  List.forall₂_same.2 fun y m => ⟨rfl, fun c _ _ => by rcases h y m with e | ⟨v, e⟩ <;> rw [e] <;> rfl⟩
theorem saltOf_gives {d d'} (e : X.Name u.book d d') : X.Gives S u (saltOf p d K l) (X.own (KeyMoves.saltOf X.G.D p d' (X.G.com K) l))
    (·.Has (.key (KeyMoves.saltOf X.G.D p d' (X.G.com K) l))) :=
  salts_gives.bind fun u₁ n q => (prf_gives (w' := .salt d' (X.G.com K) l) (fun c le f => by simp only [Book.word, e c (n.le.trans le) f])
    (under_plain (key_of q n.wf.fit) (by simp [Scene.aim]) (by simp [Scene.paired]))).mono fun _ _ q => q.1
theorem suOf_gives {kind L d d' list list'} (e : X.Name u.book d d') (e' : X.Stays u.book (·.pairs X.G list) list') :
    X.Gives S u (suOf K kind L d list) (X.dig (KeyMoves.suOf X.G.D (X.G.com K) kind L d' list')) (X.Name · (X.dig (KeyMoves.suOf X.G.D (X.G.com K) kind L d' list'))
      (KeyMoves.suOf X.G.D (X.G.com K) kind L d' list')) := by
  simp only [KeyMoves.suOf, Scene.D_H, dig_H]
  refine (hash_gives (w' := .rid (.setup (X.G.com K) kind L) d') fun c le f => by simp only [Book.word, Scene.task, e c le f]).bind fun u₁ n q => ?_
  exact (hash_gives (w' := .su _ list') fun c le f => by simp only [Book.word, stays_name q n.wf.fit c le f, e' c (n.le.trans le) f]).mono
    fun _ n' q' => stays_name q' n'.wf.fit
theorem claims_tied {Q t d d'} (e : X.Name b d d') : List.Forall₂ (X.Tied b) (claims K Q t d) (claims (X.G.com K) Q t d') := by
  simp only [claims, Scene.com_all, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun l _ => ⟨rfl, rfl, fun c le f => by simp only [Book.word, e c le f], rfl⟩
theorem claims_length {Q t d} (ok : K.Ok X.G.D) : (claims K Q t d : List (Need T)).length ≤ 128 := by
  rw [claims, List.length_map]
  exact rising_length fun j m => by have := mem_Icc.1 (mem_inter.1 m).2; have := ok.2.1; omega
/-- The signatures of the lines in `Q` on a claim. -/
theorem claims_sim {ev Q t d d'} {s' : State (On T)} (e : X.Name u.book d d')
    (pr : (∀ y ∈ claims (X.G.com K) Q t d', X.Pass u.signed ev y) → ∀ y ∈ claims (X.G.com K) Q t d', X.Proved s' y) :
    X.Sim S u (all (rising Q) fun l => signed ev K l (.claim K l t d)) (if (∀ y ∈ claims (X.G.com K) Q t d', X.Pass u.signed ev y) ∧
      ∀ l ∈ Q, s'.Signed X.G.D (X.G.com K) l (.claim (X.G.com K) l t d') then some () else none) fun _ _ _ => True := by
  have mem {y} : y ∈ claims (X.G.com K) Q t d' ↔ ∃ l ∈ Q, l ∈ K.all ∧ y = Need.sig (X.G.com K) l (.claim (X.G.com K) l t d') := by
    simp only [claims, Scene.com_all, List.mem_map, mem_rising, mem_inter]
    exact ⟨fun ⟨l, a, e⟩ => ⟨l, a.1, a.2, e.symm⟩, fun ⟨l, a, c, e⟩ => ⟨l, ⟨a, c⟩, e.symm⟩⟩
  have all {l x} (e : x ∈ (X.G.com K).line l) : l ∈ K.all := X.G.com_all ▸ Com.mem_all_of_line e
  have := Sim.all (X := X) (S := S) (u := u) (l := rising Q) (f := fun l => signed ev K l (.claim K l t d))
    (p := fun l => X.Pass u.signed ev (.sig (X.G.com K) l (.claim (X.G.com K) l t d'))) fun u' n l _ => by
      obtain ⟨o, s, a, -⟩ := signed_sim (X := X) (S := S) (u := u') (K := K) (j := l) (ev := ev) (w := .claim K l t d) (w' := .claim (X.G.com K) l t d')
        (fun c le f => by simp only [Book.word, e c (n.le.trans le) f]) (Easy.of _ rfl)
      exact ⟨o, s.mono fun _ _ _ _ _ r => r.1, n.signed ▸ a⟩
  refine this.cond ?_
  simp only [mem_rising]
  constructor
  · intro a
    have a' : ∀ y ∈ claims (X.G.com K) Q t d', X.Pass u.signed ev y := fun y m => by obtain ⟨l, c, -, rfl⟩ := mem.1 m; exact a l c
    exact ⟨a', fun l c => let ⟨_, m, _⟩ := a l c; pr a' _ (mem.2 ⟨l, c, all m, rfl⟩)⟩
  · exact fun a l c => let ⟨_, m, _⟩ := a.2 l c; a.1 _ (mem.2 ⟨l, c, all m, rfl⟩)
theorem cast_length (fine : r'.Fine X.G.D p n) : (roles r'.sets.1 r'.sets.2).length ≤ 256 ∧ r'.others.length ≤ 128 ∧ (roles ∅ r'.sets.2).length ≤ 128 ∧
    (∀ j ∈ r'.sets.1, j ∈ lines) ∧ ∀ j ∈ r'.sets.2, j ∈ lines := by
  have bound (l : Role) (m : l ∈ roles r'.sets.1 r'.sets.2) : 1 ≤ l.index ∧ l.index ≤ 128 := by
    by_cases h2 : 2 ≤ r'.step
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (fine.lines l (fine.cast_invited h2 m))
      have := mem_Icc.1 (Com.mem_all_of_line hx); have := (fine.sides l.new).1.2.1; omega
    · simp [KeyMoves.Run.sets, fine.early (by omega), mem_roles] at m
  have h1 (j) (m : j ∈ r'.sets.1) := bound ⟨false, j⟩ (mem_roles.2 m)
  have h2 (j) (m : j ∈ r'.sets.2) := bound ⟨true, j⟩ (mem_roles.2 m)
  have l1 := rising_length h1; have l2 := rising_length h2
  have l0 : (rising ∅).length = 0 := rfl
  refine ⟨by simp only [roles, List.length_append, List.length_map]; omega, (List.length_filter_le ..).trans ?_, ?_, fun j m => ?_, fun j m => ?_⟩
  · simp only [roles, List.length_append, List.length_map]; omega
  · simp only [roles, List.length_append, List.length_map]; omega
  · have := h1 j m; simp only [lines, List.mem_range'_1]; dsimp only at this; omega
  · have := h2 j m; simp only [lines, List.mem_range'_1]; dsimp only at this; omega

variable (h : X.Run u.book p r r') (fine : r'.Fine X.G.D p n) (h2 : 2 ≤ r.step) (zero : 0 ∈ X.miss ∧ 0 ∈ X.lost)
include h h2 in
theorem tag_word (f : X.Fine u.book) {i l l' x x'} {c c' : Ct (On T)} (hc : X.Stays u.book (·.ct X.G c) c') (e : X.Stays u.book (·.entry X.G (X.G.Takes r'.th l') x) x') :
    X.Word u.book (.tag i l l' r.th c x) (.tag i l l' r'.th c' x') := fun b le g => by
  simp only [Book.word, (h.fields f).th h2 b le g, hc b le g, e b le g]
theorem under_tag {k k' i l l' th c x} (e : X.Key b k k') : X.Under b k (.tag i l l' th c x) k' := under_plain e (by simp [Scene.aim]) (by simp [Scene.paired])
set_option linter.unusedSectionVars false
include h fine h2
theorem heed_tied (f : X.Fine u.book) {x x'} (e : X.Entries u.book (fun _ => r.me) r'.th x x') : List.Forall₂ (X.Tied u.book) (heed r i x) (heed r' i x') := by
  have F := h.fields f
  refine List.rel_filterMap (fun y y' ⟨e₁, e₂⟩ => ?_) e
  rw [e₁, F.me]
  have o := F.out y.1; have g := F.got y.1
  revert o g
  generalize r.out y.1 = a, r'.out y.1 = a', r.got y.1 = c, r'.got y.1 = c'
  rintro (o | _) (g | _)
  · exact .some ⟨tag_word h h2 f (came_parts g).1 e₂, under_tag (own_parts o).2.2, rfl⟩
  all_goals exact .none
theorem tags_gives {x x'} (e : X.Entries u.book id r'.th x x') : X.Gives S u (tags r i x) ((r'.tags i x').map fun y => X.str (.mac y.1 (X.G.H y.2)))
    fun b => ∀ y ∈ r'.tags i x', b.Has (.mac y.1 (X.G.H y.2)) := by
  refine .intro fun _ f => ?_
  have F := h.fields f
  refine Gives.mapM₂ (P := fun y y' => X.Word u.book y.2 y'.2 ∧ X.Under u.book y.1 y'.2 y'.1 ∧ (Term.hash y'.2).plain = true)
    (List.rel_filterMap (fun y y' ⟨e₁, e₂⟩ => ?_) e) (fun _ => .has _) fun u' n y y' _ c => (mac_gives (c.1.up n.le) (c.2.1.up n.le) c.2.2).mono fun _ _ q => q.1
  rw [e₁, F.me]
  have o := F.out y.1; have g := F.got y.1
  revert o g
  generalize r.out y.1 = a, r'.out y.1 = a', r.got y.1 = c, r'.got y.1 = c'
  rintro (o | _) (g | _)
  · exact .some ⟨tag_word h h2 f (own_parts o).1 e₂, under_tag (came_parts g).2.2, rfl⟩
  all_goals exact .none
/-- The tags that a run tests. No such word is stale, since the own line is honest. -/
theorem hears_sim {A : Type} {ev} {s' : State (On T)} {x : List A} {g g' : A → Role × Entry (On T)} (e : X.Entries u.book (fun _ => r.me) r'.th (x.map g) (x.map g'))
    (pr : (∀ y ∈ heed r' i (x.map g'), X.Pass u.signed ev y) → ∀ y ∈ heed r' i (x.map g'), X.Proved s' y)
    (own : ∀ a ∈ x, ∀ w, (g' a).2 = .part w → X.G.Takes r'.th r.me) :
    X.Sim S u (all x fun a => hears ev r i (g a).1 (g a).2) (if (∀ y ∈ heed r' i (x.map g'), X.Pass u.signed ev y) ∧
      ∀ a ∈ x, ∃ o ∈ r'.out (g' a).1, ∃ c ∈ r'.got (g' a).1, s'.Tagged X.G.D o.tagKey (.tag i (g' a).1 r'.me r'.th c.ct (g' a).2) then some () else none)
      fun _ _ _ => True := by
  refine .intro fun _ f => ?_
  have F := h.fields f
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] at e
  have mem {y} : y ∈ heed r' i (x.map g') ↔ ∃ a ∈ x, ∃ o ∈ r'.out (g' a).1, ∃ c ∈ r'.got (g' a).1,
      y = Need.tag o.tagKey (.tag i (g' a).1 r'.me r'.th c.ct (g' a).2) := by
    simp only [heed, List.mem_filterMap, List.mem_map, exists_exists_and_eq_and, Option.mem_def]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    rcases r'.out (g' a).1 with _ | o <;> rcases r'.got (g' a).1 with _ | c <;> simp [eq_comm]
  have := Sim.all (X := X) (S := S) (u := u) (l := x) (f := fun a => hears ev r i (g a).1 (g a).2) (p := fun a => ∃ o ∈ r'.out (g' a).1, ∃ c ∈ r'.got (g' a).1,
      X.Pass u.signed ev (.tag o.tagKey (.tag i (g' a).1 r'.me r'.th c.ct (g' a).2))) fun u' n a m => by
    obtain ⟨e₁, e₂⟩ := e a m
    rw [e₁, F.me, hears]
    have o := F.out (g a).1; have c := F.got (g a).1
    revert o c
    generalize r.out (g a).1 = a, r'.out (g a).1 = a', r.got (g a).1 = c, r'.got (g a).1 = c'
    rintro (o | _) (c | _)
    · refine ⟨_, (tagged_gives (S := S) (ev := ev) ((tag_word h h2 f (came_parts c).1 e₂).up n.le) ((under_tag (own_parts o).2.2).up n.le)).sim,
        by simp [n.signed]⟩
    all_goals exact ⟨none, Ends.failure, by simp⟩
  refine this.cond ?_
  constructor
  · intro a
    have a' : ∀ y ∈ heed r' i (x.map g'), X.Pass u.signed ev y := fun y m => by
      obtain ⟨z, m', o, ho, c, hc, rfl⟩ := mem.1 m
      obtain ⟨o', ho', c', hc', e⟩ := a z m'
      cases ho.symm.trans ho'; cases hc.symm.trans hc'; exact e
    refine ⟨a', fun z m => ?_⟩
    obtain ⟨o, ho, c, hc, -⟩ := a z m
    refine ⟨o, ho, c, hc, (pr a' _ (mem.2 ⟨z, m, o, ho, c, hc, rfl⟩)).resolve_right ?_⟩
    rintro (⟨_, _, _, _, w, e, no⟩ | ⟨_, _, _, e, -⟩)
    · injection e with _ _ e₁ e₂ _ e₃; exact no (e₁ ▸ e₂ ▸ F.me ▸ own z m w e₃)
    · cases e
  · exact fun a z m => let ⟨o, ho, c, hc, _⟩ := a.2 z m; ⟨o, ho, c, hc, a.1 _ (mem.2 ⟨z, m, o, ho, c, hc, rfl⟩)⟩
include zero
theorem runKey_gives (l : Role) : X.Gives S u (runKey r l) (.own (X.sumBits (r'.key X.G.D l))) fun b => ∀ w, X.G.aim (X.G.H w) = none → X.G.paired (X.G.H w) = true →
    X.Under b (.own (X.sumBits (r'.key X.G.D l))) w (r'.key X.G.D l) := by
  refine .intro fun _ f => ?_
  have F := h.fields f
  have o := F.out l; have c := F.got l
  have zero' (e : r'.key X.G.D l = .own 0) : X.Gives S u (pure (.own 0)) (KeyMoves.Key.own (T := On T) (X.sumBits (r'.key X.G.D l))) fun b => ∀ w,
      X.G.aim (X.G.H w) = none → X.G.paired (X.G.H w) = true → X.Under b (.own (X.sumBits (r'.key X.G.D l))) w (r'.key X.G.D l) := by
    rw [e]; exact .pure fun w a e => under_zero zero.2 a e
  unfold runKey
  rcases ea : r.out l with _ | a <;> rcases ea' : r'.out l with _ | a' <;> rcases ec : r.got l with _ | d <;> rcases ec' : r'.got l with _ | d' <;>
    rw [ea, ea'] at o <;> rw [ec, ec'] at c <;> cases o <;> cases c
  any_goals exact zero' (by simp only [KeyMoves.Run.key, ea', ec'])
  rename_i o c
  have word {i j} {ct ct' : Ct (On T)} (e : X.Stays u.book (·.ct X.G ct) ct') : X.Word u.book (.pair i j r.rid ct) (.pair i j r'.rid ct') := fun b le g => by
    simp only [Book.word, F.rid h2 b le g, e b le g]
  have under {k k' i j rid ct} (e : X.Key u.book k k') : X.Under u.book k (.pair i j rid ct) k' := under_plain e (by simp [Scene.aim]) (by simp [Scene.paired])
  refine (prf_gives (word (came_parts c).1) (under (own_parts o).2.1)).bind fun u₁ n₁ q₁ =>
    (prf_gives ((word (own_parts o).1).up n₁.le) ((under (came_parts c).2.1).up n₁.le)).bind fun u₂ n₂ q₂ => ?_
  rw [← F.me] at q₁ q₂ ⊢
  rcases mates_of_fine fine (F.step ▸ h2) ea' ec' with ⟨m, e⟩ | ⟨m, e⟩ <;> rw [e]
  · exact .pure fun w a p => under_pair m (q₁.1.up n₂.le) q₂.1 n₂.wf.fit a p
  · exact (Gives.pure fun w a p => under_pair m q₂.1 (q₁.1.up n₂.le) n₂.wf.fit a p).eq' (congrArg _ (congrArg KeyMoves.Key.own (Nat.xor_comm ..)))
theorem kappa_gives : X.Gives S u (kappa r l) (X.own (r'.kappa X.G.D l)) (·.Has (.key (r'.kappa X.G.D l))) := by
  refine .intro fun _ f => (runKey_gives h fine h2 zero _).bind fun u₁ n q => ?_
  have F := h.fields f
  rw [KeyMoves.Run.kappa, F.me]
  exact (prf_gives (w' := .setup r'.rid _ _) (fun b le g => by simp only [Book.word, F.rid h2 b (n.le.trans le) g])
    (q _ (by simp [Scene.aim]) (by simp [Scene.paired]))).mono fun _ _ q => q.1
theorem pairKey_gives : X.Gives S u (pairKey r l) (X.own (r'.pairKey X.G.D l)) (·.Has (.key (r'.pairKey X.G.D l))) := by
  refine .intro fun _ f => (runKey_gives h fine h2 zero _).bind fun u₁ n q => ?_
  have F := h.fields f
  rw [KeyMoves.Run.pairKey, F.me]
  exact (prf_gives (w' := .last r'.rid _ _) (fun b le g => by simp only [Book.word, F.rid h2 b (n.le.trans le) g])
    (q _ (by simp [Scene.aim]) (by simp [Scene.paired]))).mono fun _ _ q => q.1
theorem stream_gives {g x} : X.Gives S u (stream r l g x) (X.own (r'.stream X.G.D l g x)) (·.Has (.key (r'.stream X.G.D l g x))) :=
  .intro fun _ f => (kappa_gives h fine h2 zero).bind fun u₁ n q =>
    (prf_gives (w' := .send r'.rid g x) (fun b le e => by simp only [Book.word, (h.fields f).rid h2 b (n.le.trans le) e])
      (under_plain (key_of q n.wf.fit) (by simp [Scene.aim]) (by simp [Scene.paired]))).mono fun _ _ q => q.1
theorem pads_gives (l i j : Role) (c : ℕ) : X.Gives S u (pads r l i j c) ((List.range c).map fun a => (X.t (some (r'.key X.G.D l), X.G.H (.deal r'.rid i j a))).1,
    (X.t (some (r'.key X.G.D l), X.G.H (.coinPad r'.rid i j))).1.2) fun _ => True := by
  refine .intro fun _ f => (runKey_gives h fine h2 zero l).bind fun u₁ n q => ?_
  have rid := ((h.fields f).rid h2).up n.le
  refine (Gives.mapM (Q := fun _ _ => True) (fun _ => .true) fun u₂ n₂ a _ => (value_gives (w' := .deal r'.rid i j a)
    (fun b le g => by simp only [Book.word, rid b (n₂.le.trans le) g]) ((q _ (by simp [Scene.aim]) (by simp [Scene.paired])).up n₂.le)).map _).bind fun u₂ n₂ _ => ?_
  exact (value_gives (w' := .coinPad r'.rid i j) (fun b le g => by simp only [Book.word, rid b (n₂.le.trans le) g])
    ((q _ (by simp [Scene.aim]) (by simp [Scene.paired])).up n₂.le)).bind fun _ _ _ => .pure trivial
end Case

end KeyMoves.Bytes
