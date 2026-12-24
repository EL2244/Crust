import Refine.Freshet.Proof.Carry.Votes.Model
import Refine.Freshet.Proof.Carry.Votes.Claim
import Refine.Freshet.Proof.Carry.Frame
/-! # The relation after a vote -/
noncomputable section
namespace Refine.Freshet.Whole.Votes
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label)
open Refine.RangeKeys.Spec (Vals cut zeros pack lagrange points addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
variable [Lock] {Y : Setting}
open Refine.Freshet.Whole.Frame

variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {c : Ask} {g : Group} {grp : prepare.shape.Group}
  {s : State Y} {t : Kept Y} {m : Dealing.State Y.G} {R : Fresh Y} {p p' : Proc} {r : Told} {τ : Table} {z z' x x' : Holding}
/-- The calls on a voter. -/
def Vote : Ask → Prop | .notarize _ | .finalize .. | .pass .. => True | _ => False
omit [Lock] in
theorem Vote.later (h : Vote c) : Later c := by cases c <;> trivial
theorem after_vote (hc : Vote c) {y y' : Local} (hy : ∀ u, y ≠ .greeted u) (n : Notes Y) (got w) : n.after g l R got y c y' w = n := by
  cases y <;> cases c <;> first | rfl | exact hc.elim | exact (hy _ rfl).elim
theorem step_idle (hc : Vote c) {y : Local} (hy : ∀ τ u, y ≠ .voter τ u) (O g sh me seed lasting) :
    step O g sh me seed lasting y c = (y, none) := by
  cases y <;> cases c <;> first | rfl | exact hc.elim | exact (hy _ _ rfl).elim
theorem serves_idle (hc : Vote c) {y : Local} (hy : ∀ τ u, y ≠ .voter τ u) : serves g κ l R t y c = pure (plainly (y, none) t) := by
  cases y <;> cases c <;> first | rfl | exact hc.elim | exact (hy _ _ rfl).elim
theorem closed_vote (hc : Vote c) (hp : p'.read = p.read ∨ ∃ τ x, p.read = .voter τ x) : let y := closed g T a s κ l c R p p' r
    y.1 = none ∧ y.2.streams = s.streams ∧ y.2.pads = s.pads ∧ y.2.vouched = s.vouched := by
  unfold closed
  dsimp only
  split
  · exact hc.elim
  · exact hc.elim
  · next e e' => rw [e, e'] at hp; rcases hp with hp | ⟨_, _, hp⟩ <;> cases hp
  · next e e' => rw [e, e'] at hp; rcases hp with hp | ⟨_, _, hp⟩ <;> cases hp
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩
theorem closed_final (hp : p.read = .voter τ x) {M b y} :
    (l, τ.terms.keyFor (Y.view (bytes M.val)), bytes M.val) ∈ (closed g T a s κ l (.finalize M b) R p p' (some (.ok y))).2.finals := by
  unfold closed
  dsimp only
  rw [hp]
  exact List.mem_cons_self
/-- The votes vs and the plain votes ps are new, and f is the new reason for the mark on too few notarize votes. -/
def Adds (s s' : State Y) (vs : List (Fin Y.U × Party Y × Bool × Bytes)) (ps : List (Fin Y.U × Party Y × Bool × ℕ)) (f : Prop) : Prop :=
  s'.votes = vs ++ s.votes ∧ s'.plains = ps ++ s.plains ∧ (s'.fooled → s.fooled ∨ f)
theorem adds_first (hp : p.read = .voter τ x) {M y} :
    Adds s (closed g T a s κ l (.notarize M) R p p' (some (.ok y))).2 [(κ, l, false, bytes M.val)] [] False := by
  unfold closed; dsimp only; rw [hp]; exact ⟨rfl, rfl, .inl⟩
theorem adds_second (hp : p.read = .voter τ x) {M b y} :
    Adds s (closed g T a s κ l (.finalize M b) R p p' (some (.ok y))).2 [(κ, l, true, bytes M.val)] [] (s.Few κ false (bytes M.val)) := by
  unfold closed; dsimp only; rw [hp]; exact ⟨rfl, rfl, id⟩
theorem adds_plain (hp : p.read = .voter τ x) {final view y} : Adds s (closed g T a s κ l (.pass final view) R p p' (some (.ok y))).2 []
    ((τ.terms.place view.val).toOption.toList.map (κ, l, final, ·)) False := by
  unfold closed; dsimp only; rw [hp]; exact ⟨rfl, rfl, .inl⟩
/-- The votes of the game fit the kept votes and the notarize votes of the model. -/
def Tally (s : State Y) (κ : Fin Y.U) (l : Party Y) (sent : Bool → ℕ → Option (Bytes × Bytes × Bytes))
    (v1 : Fin Y.G.V → Option (Bytes × Dig × (Fin 32 → Fin 256))) : Prop :=
  (∀ b M, (κ, l, b, M) ∈ s.votes → M ≠ [] ∧ ∃ u ∈ sent b (Y.view M), u.1 = M) ∧ (∀ b p, (κ, l, b, p) ∈ s.plains → sent b p = some ([], plain, [])) ∧
    ∀ v M d c, v1 v = some (M, d, c) → (κ, l, false, M) ∈ s.votes
theorem Tally.grow {s' : State Y} {sent sent' v1 v1' vs ps f} (old : Tally s κ l sent v1) (A : Adds s s' vs ps f)
    (keep : ∀ b p u, sent b p = some u → sent' b p = some u)
    (votes : ∀ b M, (κ, l, b, M) ∈ vs → M ≠ [] ∧ ∃ u ∈ sent' b (Y.view M), u.1 = M) (plains : ∀ b p, (κ, l, b, p) ∈ ps → sent' b p = some ([], plain, []))
    (first : ∀ v M d c, v1' v = some (M, d, c) → v1 v = some (M, d, c) ∨ (κ, l, false, M) ∈ vs) : Tally s' κ l sent' v1' := by
  rw [Tally, A.1, A.2.1]
  refine ⟨fun b M c => (List.mem_append.1 c).elim (votes b M) fun c => ?_, fun b p c => (List.mem_append.1 c).elim (plains b p) fun c => ?_,
    fun v M d c e => List.mem_append.2 ((first v M d c e).symm.imp_right (old.2.2 v M d c))⟩
  · obtain ⟨ne, u, hu, e⟩ := old.1 b M c
    exact ⟨ne, u, keep _ _ _ hu, e⟩
  · exact keep _ _ _ (old.2.1 b p c)
omit [Lock] in
theorem keep_update {α : Type} {sent : Bool → ℕ → Option α} {b p w} (h : ∀ u ∈ sent b p, u = w) (b' p' u) (e : sent b' p' = some u) :
    update sent b (update (sent b) p (some w)) b' p' = some u := by
  by_cases hb : b' = b
  · subst hb
    rw [update_self]
    by_cases hp : p' = p
    · subst hp; rw [update_self, h u e]
    · rwa [update_of_ne hp]
  · rwa [update_of_ne hb]
omit [Lock] in
theorem place_ne_nil {M : Bytes} {p} (e : τ.placeOf M = .ok p) : M ≠ [] := by
  rintro rfl
  have := (named (place_of e).1).2.2.2
  rw [Terms.viewOf, if_pos (.inl (by simp))] at this
  cases this
/-- T signers hold N - 2f honest ones. -/
theorem enough (ok : Y.Ok) {listed : Finset (Party Y)} (card : listed.card = Y.s.t) {M : Bytes}
    (h : ∀ j ∈ listed, j ∉ Y.C → (κ, j, false, M) ∈ s.votes) : ¬ s.Few κ false M := by
  have key (S : Finset (Party Y)) (hS : ∀ j ∉ Y.C, (κ, j, false, M) ∈ s.votes → j ∈ S) : ¬ S.card < Y.s.n - 2 * Y.s.f := by
    have sub : listed ⊆ S ∪ Y.C := fun j hj => by
      by_cases c : j ∈ Y.C
      exacts [Finset.mem_union_right _ c, Finset.mem_union_left _ (hS j c (h j hj c))]
    have := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
    rw [card, ok.corrupt, Spec.Setting.t] at this
    omega
  exact key _ fun j hj c => by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj, c⟩
/-- A vote is asked of an honest party. -/
structure Call (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) (s : State Y) (t : Kept Y) (m : Dealing.State Y.G) (grp : prepare.shape.Group)
    (κ : Fin Y.U) (l : Party Y) (c : Ask) (R : Fresh Y) (p' : Proc) (r : Told) : Prop where
  (rel : Rel T a k s t m) (group : s.group = some grp) (honest : l ∉ Y.C) (vote : Vote c) (good : p'.Good (groupOf Y a grp))
  (sound : (closed (groupOf Y a grp) T a s κ l c R (s.hall.proc κ l) p' r).2.sound)
/-- The result v of the reduction's service fits the call. -/
def Call.Ends (_ : Call T a k s t m grp κ l c R p' r) (v : Served Y × Dealing.State Y.G) : Prop :=
  let g := groupOf Y a grp; let y := closed g T a s κ l c R (s.hall.proc κ l) p' r
  v.1.2.2.2.2.Stopped ∨ v.1.2.1 = r ∧ v.1.2.2.1 = y.1 ∧ Rel T a k y.2 (relayed g κ l R t (t.hall.proc κ l) c v.1) v.2
theorem Lifts.not_greeted {y y' : Local} (h : Lifts T a g κ l t m y y') : (∀ u, y ≠ .greeted u) ∧ ∀ u, y' ≠ .greeted u :=
  ⟨fun u e => by subst e; cases y' <;> exact h, fun u e => by subst e; cases y <;> exact h⟩
namespace Call
variable (h : Call T a k s t m grp κ l c R p' r)
include h
theorem noted_eq : noted (groupOf Y a grp) T a s κ l c R (s.hall.proc κ l).read p'.read r = s.notes κ l :=
  after_vote h.vote (Lifts.not_greeted (lifts h.rel h.group κ h.honest)).2 ..
theorem relayed_eq (v) : (relayed (groupOf Y a grp) κ l R t (t.hall.proc κ l) c v).notes κ l = t.notes κ l :=
  (relayed_notes ..).trans (after_vote h.vote (Lifts.not_greeted (lifts h.rel h.group κ h.honest)).1 ..)
/-- The call changes the process alone. -/
theorem quiet (hp : p'.read = (s.hall.proc κ l).read ∨ ∃ τ x, (s.hall.proc κ l).read = .voter τ x) {y : Local}
    (L : Lifts T a (groupOf Y a grp) κ l t m y p'.read)
    (signed : ∀ b ∈ signedOf r, Reserved l b → SignedAt T (groupOf Y a grp) t m l b)
    (votes : let s' := (closed (groupOf Y a grp) T a s κ l c R (s.hall.proc κ l) p' r).2
      Tally s' κ l (t.sent κ l) (m.proc κ l).v1 ∧ ¬ s'.fooled) : h.Ends (plainly (y, r) t, m) :=
  .inr ⟨rfl, (closed_vote h.vote hp).1.symm, rel_again h.rel h.group h.honest h.vote.later h.good rfl h.noted_eq (h.relayed_eq _)
    (closed_vote h.vote hp).2 L signed votes⟩
theorem tally : Tally s κ l (t.sent κ l) (m.proc κ l).v1 := (facts h.rel h.group κ).votes l
end Call
/-- **A vote**: it is enough to treat a voter. -/
theorem follows_vote (hc : Vote c) (H : ∀ s t m grp R p' r τ z x (h : Call T a k s t m grp κ l c R p' r),
    (s.hall.proc κ l).read = .voter τ x → VoterRel T a κ l t m τ z x → let g := groupOf Y a grp
    (p'.read, r) = under g κ l R (voting a T κ (t.notes κ l).sid (cut x.bytes 65 32)) (.voter τ x) c →
    ∀ v ∈ (below T a k (serves g κ l R t (.voter τ z) c) m).support, h.Ends v) : Follows T a k (.ask κ l c) := by
  refine follows_ask hc.later fun s t m grp rel hg hl _ => ⟨id, PMF.map_id _, fun R p' r good st sound => ?_⟩
  have h : Call T a k s t m grp κ l c R p' r := ⟨rel, hg, hl, hc, good, sound⟩
  have L := lifts rel hg κ hl
  show ∀ v ∈ (below T a k (serves _ κ l R t (t.hall.proc κ l) c) m).support, h.Ends v
  by_cases voter : ∃ τ x, (s.hall.proc κ l).read = .voter τ x
  · obtain ⟨τ, x, e⟩ := voter
    rw [e] at L st
    rcases hz : t.hall.proc κ l with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨τ', z⟩ | _ <;> rw [hz] at L <;> try exact L.elim
    obtain ⟨rfl, V⟩ := L
    exact H s t m grp R p' r _ z x h e V (by rw [← rel.notes]; exact st)
  · have idle : ∀ τ u, t.hall.proc κ l ≠ .voter τ u := fun τ u e => by
      rw [e] at L
      rcases e' : (s.hall.proc κ l).read with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [e'] at L <;> try exact L.elim
      exact voter ⟨_, _, e'⟩
    rw [under, step_idle hc fun τ u e => voter ⟨τ, u, e⟩] at st
    obtain ⟨e, rfl⟩ := Prod.mk.inj st
    rw [serves_idle hc idle, below_pure]
    rintro v hv
    rw [(PMF.mem_support_pure_iff ..).1 hv]
    exact h.quiet (.inl e) (e ▸ L) (fun _ hb => nomatch hb) (votes_calm rel hg (.inr nofun))

/-! ## Marks and votes -/

/-- What is kept of a notarize vote and of a finalize vote. -/
def FirstIs (T : Y.Table) (O : Oracles) (τ : Table) (x : Holding) (v : Fin Y.G.V) (sent : Option (Bytes × Bytes × Bytes))
    (w : Option (Bytes × Dig × (Fin 32 → Fin 256))) : Prop := match sent with
  | none => w = none
  | some u => u = ([], plain, []) ∧ w = none ∨ τ.placeOf u.1 = .ok v ∧ u.2.1 = .ofFn (T (.g (.digest (τ.tab ++ u.1))) : Dig) ∧ w = some (u.1, fix 64 u.2.1, fix 32 u.2.2) ∧
      ∃ h', { x with first := .replicate Y.G.V (zeros 64), second := [] }.notarize O τ u.1 = .ok (u.2.2, h')
def SecondIs (O : Oracles) (τ : Table) (x : Holding) (v : Fin Y.G.V) (sent : Option (Bytes × Bytes × Bytes)) (w : Option Bytes) : Prop :=
  match sent with
  | none => w = none
  | some u => u = ([], plain, []) ∧ w = none ∨ τ.placeOf u.1 = .ok v ∧ w = some u.1 ∧ ∀ o : Spec.Opened,
      o.message = u.1 → o.dig = Spec.digest O τ.tab u.1 → (∃ ch, o.challenge O τ = .ok ch ∧ ch.mu = u.2.1) →
        ∃ h', { x with first := [], second := .replicate Y.G.V (zeros 64) }.finalize O τ u.1 o = .ok (u.2.2, h')
theorem firstIs (V : VoterRel T a κ l t m τ z x) (v) :
    FirstIs T (voting a T κ (t.notes κ l).sid (cut x.bytes 65 32)) τ x v (t.sent κ l false v) ((m.proc κ l).v1 v) := V.first v
theorem secondIs (V : VoterRel T a κ l t m τ z x) (v) :
    SecondIs (voting a T κ (t.notes κ l).sid (cut x.bytes 65 32)) τ x v (t.sent κ l true v) ((m.proc κ l).v3 v) := V.second v
/-- New marks keep the tie. -/
theorem remark_first (V : VoterRel T a κ l t m τ z x) {f : List Bytes} (hf : f.length = x.first.length) :
    VoterRel T a κ l t m τ { z with first := f } { x with first := f } :=
  have ⟨h1, h2, h3, h4, _, h6, h7, h8, h9⟩ := V.same
  ⟨⟨h1, h2, h3, h4, rfl, h6, h7, hf.trans h8, h9⟩, V.table, V.plan, V.first, V.second⟩
theorem remark_second (V : VoterRel T a κ l t m τ z x) {f : List Bytes} (hf : f.length = x.second.length) :
    VoterRel T a κ l t m τ { z with second := f } { x with second := f } :=
  have ⟨h1, h2, h3, h4, h5, _, h7, h8, h9⟩ := V.same
  ⟨⟨h1, h2, h3, h4, h5, rfl, h7, h8, hf.trans h9⟩, V.table, V.plan, V.first, V.second⟩
/-- The relation after a first vote. -/
theorem Call.voted (h : Call T a k s t m grp κ l c R p' r) (hp : (s.hall.proc κ l).read = .voter τ x') (hp' : p'.read = .voter τ x)
    (V : VoterRel T a κ l t m τ z x) {v1 v3 sent} (kept : ∀ v u, (m.proc κ l).v1 v = some u → v1 v = some u)
    (first : ∀ v, FirstIs T (voting a T κ (t.notes κ l).sid (cut x.bytes 65 32)) τ x v (sent false v) (v1 v))
    (second : ∀ v, SecondIs (voting a T κ (t.notes κ l).sid (cut x.bytes 65 32)) τ x v (sent true v) (v3 v))
    (finals : ∀ v M, v3 v = some M → (m.proc κ l).v3 v = some M ∨ (l, (PK.of a (t.keys κ l (Dealing.keyOf v))).encode, M) ∈
      (closed (groupOf Y a grp) T a s κ l c R (s.hall.proc κ l) p' r).2.finals)
    (signed : ∀ b ∈ signedOf r, ∃ v M d u, v1 v = some (M, d, u) ∧ Y.view M = v.val ∧ d = T (.g (.digest (τ.tab ++ M))) ∧
      b = stringOf (groupOf Y a grp) (l + 1) (statement τ.tab (.ofFn u) M))
    (votes : let s' := (closed (groupOf Y a grp) T a s κ l c R (s.hall.proc κ l) p' r).2; Tally s' κ l sent v1 ∧ ¬ s'.fooled) :
    h.Ends (plainly (.voter τ z, r) { t with sent := update t.sent κ (update (t.sent κ) l sent) }, m.put κ l { m.proc κ l with v1, v3 }) := by
  obtain ⟨c0, c1, c2, c3⟩ := closed_vote (g := groupOf Y a grp) (T := T) (a := a) (s := s) (κ := κ) (l := l) (R := R) (p' := p') (r := r)
    h.vote (.inr ⟨_, _, hp⟩)
  refine .inr ⟨rfl, c0.symm, ?_⟩
  have model : ModelAt κ l m (m.put κ l { m.proc κ l with v1, v3 }) := ModelAt.put rfl (fun _ => id) (fun _ => id) kept
  generalize hm : m.put κ l { m.proc κ l with v1, v3 } = m' at model
  have q : m'.proc κ l = { m.proc κ l with v1, v3 } := by rw [← hm, Dealing.State.put]; simp only [update_self]
  have inbox (j) : (m'.proc κ j).inbox l = (m.proc κ j).inbox l := by
    by_cases e : j = l
    · rw [e, q]
    · rw [← hm, Dealing.State.put]; simp only [update_self, update_of_ne e]
  have keptAt : KeptAt κ l t { t with sent := update t.sent κ (update (t.sent κ) l sent) } :=
    ⟨rfl, h.rel.running, fun _ => id, id, fun _ _ e => ⟨rfl, rfl, rfl, rfl, rfl, rfl, update_away _ _ e⟩⟩
  have S := stands_after (R := R) (R' := R) (p' := p') (r := r) (v := plainly (.voter τ z, r) _) h.rel h.group h.honest h.vote.later keptAt model
  have N := h.relayed_eq (plainly (.voter τ z, r) { t with sent := update t.sent κ (update (t.sent κ) l sent) })
  obtain ⟨π, ρ, hold, plan⟩ := V.plan
  have table := plan.2.1
  have keys := plan.2.2.1
  refine rel_moved h.rel h.group h.honest h.vote.later h.good h.sound keptAt model (by rw [N, h.noted_eq, h.rel.notes]) ?_
    ⟨S.named (by rw [N]) (by rw [N]), S.links (by rw [N]) (by rw [N]) rfl, S.out rfl, S.passes (by rw [N]) (by rw [c1]),
      S.echoed (by rw [N]) (by rewrite [N]; exact fun _ => id) (by rw [N]) (by rw [N]),
      S.decided (by rw [N]) (.inl (by rw [N])) (by rewrite [N]; exact fun _ => id) (by rw [N]; exact fun _ e _ => e) (by rw [N]) (by rw [N]) (by rw [q]) (by rw [q]),
      S.columns (by rw [N]) (by rw [c2]) rfl rfl (.inl (by rw [q])) inbox, fun v M u e e' => ?_, fun e => ?_, ?_⟩ (fun b hb _ => ?_)
    (S.vouched c3 rfl rfl (by rw [q])) ⟨votes.2, closed_fair h.rel.truly fun _ _ _ e => by rw [hp] at e; cases e⟩
  · rw [hp']
    refine ⟨rfl, V.same, V.table, ⟨π, ρ, model.holdsDeal hold, ?_⟩, fun v => ?_, fun v => ?_⟩
    · rw [q]; exact plan
    · have := first v
      rw [← N] at this
      simp only [Frame.relayed, plainly, update_self, q] at this ⊢
      exact this
    · have := second v
      rw [← N] at this
      simp only [Frame.relayed, plainly, update_self, q] at this ⊢
      exact this
  · rw [q] at e e'
    cases (keys _).symm.trans e'
    exact (finals v M e).elim (fun o => closed_same.2.2.2.2.1 ((facts h.rel h.group κ).finals l v M _ o (keys _))) id
  · rw [q] at e; cases table.symm.trans e
  · simp only [VotesAt, Frame.relayed, plainly, update_self, q]; exact votes.1
  · obtain ⟨v, M, d, u, e1, e2, e3, e4⟩ := signed b hb
    have e : (τ.tab ++ τ.terms.bytes).take 64 = τ.tab := List.take_left' V.table.2.2.1
    exact .inr (.inr ⟨κ, v, M, d, u, _, V.table.2.2.2.2, rfl, rfl, by rw [q]; exact e1, e2, by rw [e]; exact e3, by rw [e]; exact e4⟩)

/-! ## Programs with one result -/

theorem ends_pure {α : Type} {P : α × Dealing.State Y.G → Prop} {v : α} (h : P (v, m)) : ∀ w ∈ (below T a k (pure v) m).support, P w :=
  fun w hw => by rw [(PMF.mem_support_pure_iff ..).1 hw]; exact h
theorem fetch_then {α : Type} {T' : Y.Table} {zs} {f : Y.Table → Below Y α} {P : α × Dealing.State Y.G → Prop} (hz : ∀ z ∈ zs, Callable z)
    (h : ∀ T'' : Y.Table, (∀ z, z ∈ zs ∨ T' z = T z → T'' z = T z) → ∀ v ∈ (below T a k (f T'') m).support, P v) :
    ∀ v ∈ (below T a k (fetch T' zs >>= f) m).support, P v := by
  rw [below_bind, below_fetch T a k T' zs hz, PMF.pure_bind]
  refine h _ fun z e => ?_
  by_cases c : z ∈ zs
  · exact if_pos c
  · exact (if_neg c).trans (e.resolve_left c)
theorem Call.refused (h : Call T a k s t m grp κ l c R p' r) (hp : (s.hall.proc κ l).read = .voter τ x) (V : VoterRel T a κ l t m τ z x) {e}
    (st : (p'.read, r) = (.voter τ x, some (.error e))) :
    ∀ v ∈ (below T a k (pure (plainly (.voter τ z, some (.error e)) t)) m).support, h.Ends v := by
  obtain ⟨hp', rfl⟩ := Prod.mk.inj st
  exact ends_pure (h.quiet (.inr ⟨_, _, hp⟩) (hp' ▸ ⟨rfl, V⟩) (fun _ hb => nomatch hb) (votes_calm h.rel h.group (.inr nofun)))
theorem forgedIn_none {list who body} (h : forgedIn g t list who body = none) {j : Party Y} (hj : j ∉ Y.C) (hw : j.val + 1 ∈ who)
    (hs : g.m.Signed Y.O (j + 1) (body (j + 1)) (signature Y.s list (who.idxOf (j.val + 1)))) :
    (j, stringOf g (j + 1) (body (j + 1))) ∈ t.signed := by
  by_contra c
  exact List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) j (List.mem_finRange j) (@decide_eq_true _ (_) ⟨hj, hw, hs, c⟩)
omit [Lock] in
theorem body_of_string {i : ℕ} {x y : Bytes} (h : stringOf g i x = stringOf g i y) : x = y := by
  simpa only [stringOf, Nilas.formatted, Members.message, List.cons_append, List.cons.injEq, List.append_cancel_left_eq,
    true_and] using h
/-- An honest party whose statement was signed has sent its notarize vote in this session, with this check. -/
theorem vote_of_statement (h : Rel T a k s t m) (hg : s.group = some grp) (V : VoterRel T a κ l t m τ z x) {M : Bytes} (noted : Noted Y M)
    {v : Fin Y.G.V} (view : Y.view M = v.val) {j : Party Y} {u : Fin 32 → Fin 256}
    (hj : (j, stringOf (groupOf Y a grp) (j + 1) (statement τ.tab (.ofFn u) M)) ∈ t.signed) :
    (m.proc κ j).v1 v = some (M, T (.g (.digest (τ.tab ++ M))), u) := by
  have len := V.table.2.2.1
  rcases signedAt h hg hj ⟨statement τ.tab (.ofFn u) M, by
    simp only [stringOf, Members.message, (h.group grp hg).2.1], .inr (.inl ⟨rfl, by
      rwa [statement, List.drop_left' (by simp only [List.length_append, List.length_singleton, len, List.length_ofFn])]⟩)⟩ with
    ⟨_, -, q⟩ | ⟨_, -, -, q⟩ | ⟨κ', v', M', d, u', e, he, rfl, rfl, q1, q2, q3, q4⟩
  · cases (List.cons.inj (body_of_string q)).1
  · cases (List.cons.inj (body_of_string q)).1
  have := body_of_string q4
  simp only [statement, List.append_assoc, List.append_cancel_left_eq] at this
  obtain ⟨tab, et, -⟩ := (h.vouched.2.2 e he).2.1
  obtain ⟨t1, this⟩ := List.append_inj this (by rw [len, et, List.take_left' List.length_ofFn, List.length_ofFn])
  obtain ⟨t2, rfl⟩ := List.append_inj this (by rw [List.length_ofFn, List.length_ofFn])
  cases List.ofFn_injective t2
  obtain rfl : v = v' := Fin.ext (view.symm.trans q2)
  obtain rfl : κ = e.1 := h.vouched.2.1 _ V.table.2.2.2.2 e he ((List.take_left' len).trans t1)
  rw [q1, q3, t1]

end Refine.Freshet.Whole.Votes
