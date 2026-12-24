import Refine.GraupelReshare.Statement.Sha
import Refine.GraupelReshare.Proof.Hash
import Refine.Graupel.Proof.Sha
import Refine.Graupel.RawGame
import Common.Hops.Proof.LawComp
/-! # The inputs that honest machines hash are well formed -/
noncomputable section
namespace Refine.GraupelReshare.Sha
open Classical Finset Function Common Common.Threshold Rust _root_.Graupel Graupel.Reshare
open Refine.Graupel (ascii)
open Refine.Graupel.Hash (hashBytes hashInput)
open Refine.Graupel.Sha (Blocks Tells Formed Good steps)
open Hash (runInput First)
open Fips204.Keccak (sha3)
variable {E : Evaluator} {L : Line} {M : Mlkem} {F : Prims E L Capsule} {τ : Published → Digest} {T : Table} {α β : Type}
  {K K' : List (Hashed E L)}

variable (F τ T) in
/-- The input has a string, and the handle of a group key is the hash of an input in K. -/
def Fine (K : List (Hashed E L)) : Hashed E L → Prop
  | .inl x => Formed T x ∨ ∃ t n, t < 256 ∧ n < 256 ∧ x = .sharing T.toPublished t n
  | .inr x => (runInput τ x).isSome ∧ ∀ pub t n h, x = .group pub t n h → pub = T.toPublished ∧
      ∃ v l, .inr (.handle v l) ∈ K ∧ F.hash (.inr (.handle v l)) = h
theorem Fine.mono (sub : K ⊆ K') : ∀ {x}, Fine F τ T K x → Fine F τ T K' x
  | .inl _, h => h
  | .inr _, h => ⟨h.1, fun _ _ _ _ e => (h.2 _ _ _ _ e).imp_right fun ⟨v, l, m, u⟩ => ⟨v, l, sub m, u⟩⟩
variable (F τ T) in
/-- Each input of the hash is fine beside those before it, and each result meets Q. -/
def Says (Q : α → Prop) : Steps E L Capsule α → List (Hashed E L) → Prop
  | .ret a, _ => Q a
  | .draw _ k, K => ∀ b, Says Q (k b) K
  | .ask (.hash x) k, K => Fine F τ T K x ∧ Says Q (k (F.hash x)) (x :: K)
  | .ask (.oracle _) k, K | .ask (.key _) k, K => ∀ r, Says Q (k r) K
theorem Says.mono {Q : α → Prop} {p : Steps E L Capsule α} : ∀ {K K'}, K ⊆ K' → Says F τ T Q p K → Says F τ T Q p K' := by
  induction p with
  | ret a => exact fun _ => id
  | draw d k ih => exact fun s h b => ih b s (h b)
  | ask x k ih =>
    intro K K' s h
    cases x
    exacts [fun r => ih r s (h r), ⟨h.1.mono s, ih _ (List.cons_subset_cons _ s) h.2⟩, fun r => ih r s (h r)]
theorem Says.bind {Q : α → Prop} {Q' : β → Prop} {p : Steps E L Capsule α} {k : α → Steps E L Capsule β} :
    ∀ {K}, Says F τ T Q p K → (∀ a, Q a → Says F τ T Q' (k a) K) → Says F τ T Q' (p >>= k) K := by
  induction p with
  | ret a => exact fun h u => u a h
  | draw d f ih => exact fun h u b => ih b (h b) u
  | ask x f ih =>
    intro K h u
    cases x
    exacts [fun r => ih r (h r) u, ⟨h.1, ih _ h.2 fun a q => (u a q).mono (List.subset_cons_self ..)⟩, fun r => ih r (h r) u]
abbrev Any (F : Prims E L Capsule) (τ : Published → Digest) (T : Table) (p : Steps E L Capsule α) (K : List (Hashed E L)) : Prop := Says F τ T (fun _ => True) p K
theorem Any.bind {Q' : β → Prop} {p : Steps E L Capsule α} {k : α → Steps E L Capsule β} (h : Any F τ T p K)
    (u : ∀ a, Says F τ T Q' (k a) K) : Says F τ T Q' (p >>= k) K := Says.bind h fun a _ => u a
theorem Any.map {Q' : β → Prop} {p : Steps E L Capsule α} {f : α → β} (h : Any F τ T p K) (u : ∀ a, Q' (f a)) :
    Says F τ T Q' (f <$> p) K := Any.bind (k := fun a => pure (f a)) h u
theorem any_keys (x : KeyCall L Capsule) : Any F τ T (keys x) K := fun _ => trivial
theorem says_hash {Q : β → Prop} {x : RunInput L} {k : Digest → Steps E L Capsule β} (h : Fine F τ T K (.inr x))
    (u : Says F τ T Q (k (F.hash (.inr x))) (.inr x :: K)) : Says F τ T Q (digestOf x >>= k) K := ⟨h, u⟩
theorem any_each : ∀ (n : ℕ) (f : Fin n → Steps E L Capsule α), (∀ i, Any F τ T (f i) K) → Any F τ T (each n f) K
  | 0, _, _ => trivial
  | n + 1, _, h => (h 0).bind fun _ => Any.bind (any_each n _ fun i => h i.succ) fun _ => trivial
theorem any_whenever {n} (p : Fin n → Prop) {f : Fin n → Steps E L Capsule α} (h : ∀ i, Any F τ T (f i) K) : Any F τ T (whenever p f) K :=
  any_each _ _ fun i => by split; exacts [(h i).map fun _ => trivial, trivial]
theorem any_tags (o : Role L) (r P rid use view) : Any F τ T (o.tags r P rid use view) K := any_whenever _ fun _ => any_keys _
theorem any_heard (o : Role L) (r P rid use view t) : Any F τ T (o.heard r P rid use view t) K :=
  Any.map (any_whenever _ fun _ => any_keys _) fun _ => trivial
theorem signed {Q : α → Prop} {p : Code E α} (h : Tells (Formed T) Q p) : ∀ K, Says F τ T Q (p.via signing) K := by
  induction p with
  | ret a => exact fun _ => h
  | draw d k ih => exact fun K b => ih b (h b) K
  | ask x k ih =>
    intro K
    cases x
    exacts [fun r => ih r (h.2 r) K, ⟨.inl (h.1 _ rfl), ih _ (h.2 _) _⟩, fun r => ih r (h.2 r) K]
/-- The machine holds the table, and its share is good. -/
def Held (T : Table) (c : Core E L) : Prop := c.table = T ∧ ∀ s ∈ c.held, Good T s
theorem plain {x : RunInput L} (h : (runInput τ x).isSome) (no : ∀ pub t n h, x ≠ .group pub t n h := by exact fun _ _ _ _ => nofun) :
    Fine F τ T K (.inr x) := ⟨h, fun _ _ _ _ e => (no _ _ _ _ e).elim⟩
theorem says_advance (small : ∀ r : L.Place, L.t r ≤ 128 ∧ L.n r ≤ 128) (c : Core E L) (g : Held T c) (r x) :
    Says F τ T (fun y => Held T y.2) (advance c r x) K := by
  have put (x) : Held T (c.put r x) := g
  have news (q : Request L) (i : Party) : q.Old (newNo i) ∨ q.New (newNo i) ↔ i.val < L.n q.new := by
    simp [Request.Old, Request.New, newNo, Number.party, Fin.ofNat, Nat.mod_eq_of_lt i.2]
  unfold advance
  dsimp only
  split
  · split
    · rename_i o _ _ u caps _ h
      refine says_hash (plain (Option.isSome_iff_exists.2 ⟨_, if_pos ⟨L.n o.q.new, fun i => (h.1 _).trans (news _ i)⟩⟩))
        (Any.bind (any_each _ _ fun k => by cases caps k; exacts [trivial, any_keys _]) fun _ => (any_tags ..).map fun _ => put _)
    · exact put _
  · split
    · exact put _
    · refine (any_heard ..).bind fun _ => ?_
      split
      · refine Any.bind (any_keys _) fun _ => Any.bind (any_whenever _ fun _ => ?_) fun _ => Any.map (any_tags ..) fun _ => ?_
        exacts [any_keys _, put _]
      · exact put _
  · split
    · refine (any_heard ..).bind fun _ => ?_
      split
      · refine Any.bind (any_whenever _ fun _ => ?_) fun _ => Any.bind (any_keys _) fun _ => ?_
        exacts [any_keys _, put _]
      · exact put _
    · exact put _
  · split
    · rename_i h
      exact says_hash (plain (Option.isSome_iff_exists.2 ⟨_, if_pos ⟨_, h.1⟩⟩)) fun _ => (any_tags ..).map fun _ => put _
    · exact put _
  · refine (any_heard ..).bind fun _ => ?_
    split <;> exact put _
  · split
    · rename_i o _ _ _ _ _ _ h
      have := small o.q.new
      refine says_hash (plain (Option.isSome_iff_exists.2 ⟨_, if_pos ⟨_, h.1⟩⟩)) ((any_keys _).bind fun _ => says_hash
        ⟨Option.isSome_iff_exists.2 ⟨_, if_pos ⟨by omega, by omega⟩⟩, ?_⟩ ((any_tags ..).map fun _ => ⟨g.1, ?_⟩))
      · rintro _ _ _ _ ⟨⟩
        exact ⟨congrArg _ g.1, _, _, List.mem_cons_self, rfl⟩
      · rintro _ ⟨⟩
        exact ⟨g.1, fun _ _ _ => nofun⟩
    · exact put _
  · exact g
theorem says_step (small : ∀ r : L.Place, L.t r ≤ 128 ∧ L.n r ≤ 128) (c : Core E L) (g : Held T c) (r)
    (x : Command (types L Capsule) ⊕ Input ⊕ Msg Capsule) : Says F τ T (fun y => Held T y.2) (c.step r x) K := by
  unfold Core.step
  dsimp only
  split
  · exact g
  · cases e : c.held with
    | none => exact g
    | some s => exact Says.bind (signed (steps s (g.2 s e) r _) K) fun y u => ⟨g.1, by rintro _ ⟨⟩; exact u⟩
  · split
    · cases c.role _ with
      | none => exact g
      | some me =>
        refine Says.bind (Q := fun y : Reply Capsule × Core E L => Held T y.2) (fun _ => says_hash (plain rfl) ?_) fun _ u => u
        refine Any.bind (any_keys _) fun _ => Any.bind (any_whenever _ fun _ => ?_) fun _ => ?_
        exacts [any_keys _, g]
    · exact g
  · exact Says.bind (says_advance small c g r _) fun _ u => u
variable (F τ T) in
def Clean (l : List (Hashed E L)) : Prop := ∀ x ∈ l, Fine F τ T l x
theorem served {Q : α → Prop} (s : Seat L) {p : Steps E L Capsule α} : ∀ l : Trace E L, Says F τ T Q p l.hashed → Clean F τ T l.hashed →
    Leaves (fun r => Q r.1 ∧ Clean F τ T r.2.hashed) (p.serve (serving (kem := M.kem) F s) l) := by
  have grow {l l' : Trace E L} {x} (e : ∀ y, y ∈ l'.hashed ↔ y ∈ x :: l.hashed) (h : Fine F τ T l.hashed x) (c : Clean F τ T l.hashed) :
      Clean F τ T l'.hashed := fun y m => ((List.mem_cons.1 ((e y).1 m)).elim (· ▸ h) (c y)).mono fun z u => (e z).2 (List.mem_cons_of_mem _ u)
  induction p with
  | ret a => exact fun _ h c => ⟨h, c⟩
  | draw d k ih => exact fun l h c b => ih b l (h b) c
  | ask x k ih =>
    intro l h c
    rcases x with z | x | x
    · exact fun r => ih r l (h r) c
    · rcases x with x | x
      · have e y : y ∈ Trace.hashed { l with base := x :: l.base } ↔ y ∈ .inl x :: l.hashed := by simp [Trace.hashed]
        exact ih _ _ (h.2.mono fun z u => (e z).2 u) (grow e h.1 c)
      · have e y : y ∈ Trace.hashed { l with runs := .inl x :: l.runs } ↔ y ∈ .inr x :: l.hashed := by
          simp [Trace.hashed, or_left_comm]
        exact ih _ _ (h.2.mono fun z u => (e z).2 u) (grow e h.1 c)
    · refine Leaves.bind (P := fun r => r.2.hashed = l.hashed) ?_ fun r e => ih _ _ (e ▸ h _) (e ▸ c)
      rcases x with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;> exact fun _ => rfl
theorem leaves_run {I I' Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (Y : Layer I R α I' R' β) {B : I → Prog Q R α} {P : β → Prop} {i}
    (h : Leaves P (Y.first i >>= fun y => (B y.1).serve Y.host y.2 >>= fun r => Y.last r.1 r.2)) : Leaves P (Y.run B i) :=
  Leaves.map _ (Leaves.serve_fst _ _ h _)
variable (C : Finset (Seat L)) (A : Reshare.Adversary (kem := M.kem) F)
attribute [local irreducible] Layer.run rings dealt in
theorem leaves_traced (small : ∀ r : L.Place, L.t r ≤ 128 ∧ L.n r ≤ 128) (short : L.last < 2 ^ 64) :
    Leaves (fun y => ∃ T : Table, y.1 = T.toPublished ∧ Clean F τ T y.2) (traced M F C A) := by
  let P (y : Published × List (Hashed E L)) : Prop := ∃ T : Table, y.1 = T.toPublished ∧ Clean F τ T y.2
  let I (g : Players (kem := M.kem) F) : Prop := (∀ s, Held g.log.pub.1 (g.core s)) ∧ Clean F τ g.log.pub.1 g.trace.hashed
  rw [traced, Hop.run_comp]
  suffices all : ∀ i, Leaves P ((players (kem := M.kem) F C fun _ g => pure (g.log.pub.1.toPublished, g.trace.hashed)).run A i) from
    leaves_run _ (Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun y _ =>
      Leaves.bind (Leaves.serve_fst _ _ (all y.1) y.2) fun _ u => u)
  refine fun i => leaves_run _ ?_
  refine Leaves.bind (P := fun y : Given (kem := M.kem) F × _ => I y.2) ?_ fun y hy => Leaves.bind (Leaves.serve (B := I) _ ?_ _ _ hy) ?_
  · refine Leaves.map _ (Leaves.of_forall (fun d => ⟨fun s => ⟨rfl, fun x e => ?_⟩, fun x m => ?_⟩) _)
    · simp only [cores] at e
      split at e <;> cases e
      exact ⟨rfl, fun _ _ _ => nofun⟩
    · simp only [Trace.hashed, Trace.first, List.map_cons, List.map_nil, List.singleton_append, List.mem_cons, List.mem_map,
        List.mem_filterMap] at m
      have := small 0
      rcases m with rfl | ⟨_, ⟨_, ⟨r, -, rfl⟩, ⟨⟩⟩, rfl⟩
      · exact .inr ⟨_, _, by simpa using (by omega : L.t (0 : L.Place) < 256), by simpa using (by omega : L.n (0 : L.Place) < 256), rfl⟩
      · have := small r; have := r.2
        refine plain (Option.isSome_iff_exists.2 ⟨_, if_pos ⟨by omega, by omega, by omega, fun k m => ?_⟩⟩)
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
        rw [List.length_ofFn]; norm_num
  · rintro x g ⟨hg, hl⟩
    cases x with
    | oracle z => exact fun _ => ⟨hg, hl⟩
    | corrupt i => exact ⟨hg, hl⟩
    | ideal _ x => exact x.elim
    | step i run x =>
      simp only [players]
      split
      · refine Leaves.map _ ((served i _ (says_step small _ (hg i) run x) hl).mono fun y hy => ⟨fun j => ?_, hy.2⟩)
        by_cases c : j = i
        · subst c; exact (congrArg (Held _) (update_self j y.1.2 g.core)).mpr hy.1
        · exact (congrArg (Held _) (update_of_ne c y.1.2 g.core)).mpr (hg j)
      · exact ⟨hg, hl⟩
  · exact fun r h => ⟨_, rfl, h.2⟩
theorem collision_eq : (toCollision (kem := M.kem) F C).run A () =
    (fun y => (y.2 ×ˢ y.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) <$> traced M F C A := by
  rw [traced, Reshare.toCollision, Hop.run_comp, Hop.run_comp]
  have inner {γ δ : Type} (f : Players (kem := M.kem) F → γ) (u : γ → δ) : (players (kem := M.kem) F C fun _ g => pure (u (f g))).run A =
      fun i => u <$> (players (kem := M.kem) F C fun _ g => pure (f g)).run A i := funext fun i => by
    simp only [Layer.run, ← Graupel.Raw.aside_map, _root_.map_bind]; rfl
  rw [inner (fun g => (g.log.pub.1.toPublished, g.trace.hashed)) fun y => (y.2 ×ˢ y.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2]
  generalize Layer.run (players (kem := M.kem) F C _) A = B
  simp only [Layer.run, ← Graupel.Raw.aside_map, _root_.map_bind, serve_map, bind_map_left]; rfl

/-! ## From two inputs to two strings -/
variable {C A} (W : Blocks F.base)
open Refine.Graupel.Sha (fix_inj outer_short strings_of outer) in
/-- A fine input is a formed input of signing, or it is read as an input of resharing. -/
theorem read (std : Standard F τ) {x} (h : Fine F τ T K x) : (∃ y, x = .inl y ∧ Formed T y ∧ strings W τ x = W.strings y) ∨
    ∃ (z : RunInput L) (w : _), w ∈ runInput τ z ∧ hashBytes w ∈ strings W τ x ∧ F.hash x = fix 64 (sha3 64 (hashBytes w)) ∧
      (x = .inr z ∨ ∃ t n, x = .inl (.sharing T.toPublished t n) ∧ z = .group T.toPublished t n (τ T.toPublished)) := by
  rcases x with y | z
  · rcases h with h | ⟨t, n, a, b, rfl⟩
    · refine .inl ⟨y, rfl, h, ?_⟩
      cases y <;> first | rfl | (rcases h with h | ⟨_, h⟩ <;> cases h)
    · have e : runInput (L := L) τ (.group T.toPublished t n (τ T.toPublished)) = some _ := if_pos ⟨a, b⟩
      exact .inr ⟨_, _, e, by simp [strings, e], (std.2.2 _ _ _ a b).trans (std.2.1 _ _ e), .inr ⟨t, n, rfl, rfl⟩⟩
  · obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 h.1
    exact .inr ⟨z, w, e, by simp [strings, e], std.2.1 _ _ e, .inl rfl⟩
theorem run_other {z : RunInput L} {w} (h : w ∈ runInput τ z) {s : String} {l} (hs : s = "graupel/ciphertexts" ∨ s = "graupel/table")
    (short : ∀ y ∈ ascii s :: l, y.length < 2 ^ 61) : hashBytes w ≠ hashBytes (s, l) := fun e => by
  have := (List.cons.inj (Graupel.Hash.flat_inj (Hash.run_short τ z w h) short e)).1
  have labels := Hash.run_label τ z w h
  revert this labels
  generalize w.1 = a
  rcases hs with rfl | rfl <;> revert a <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
    rintro _ e (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact absurd e (by decide)
open Refine.Graupel.Sha (fix_inj outer_short strings_of outer) in
theorem mixed (std : Standard F τ) {y : HashInput E} (a : Formed T y) {z : RunInput L} {w} (h : w ∈ runInput τ z)
    (e : F.hash (.inl y) = fix 64 (sha3 64 (hashBytes w))) : ∃ u ∈ W.strings y, u ≠ hashBytes w ∧ sha3 64 u = sha3 64 (hashBytes w) := by
  rcases a with a | ⟨v, rfl⟩
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 a
    exact ⟨_, strings_of W hu, Hash.kinds_apart E y τ z u hu w h, fix_inj ((std.1 _ _ hu).symm.trans e)⟩
  · exact ⟨_, List.mem_cons_self, (run_other h (.inl rfl) (outer_short W v)).symm, fix_inj ((W.digest T v).symm.trans e)⟩
theorem found (std : Standard F τ) {l : List (Hashed E L)} (c : Clean F τ T l) {x x'} (m : x ∈ l) (m' : x' ∈ l) (ne : x ≠ x')
    (e : F.hash x = F.hash x') : (∃ u ∈ l.flatMap (strings W τ), ∃ u' ∈ l.flatMap (strings W τ), u ≠ u' ∧ sha3 64 u = sha3 64 u') ∨
      ∃ v k, .inr (.handle v k) ∈ l ∧ F.hash (.inr (.handle v k)) = τ T.toPublished := by
  have into {x u} (m : x ∈ l) (h : u ∈ strings W τ x) : u ∈ l.flatMap (strings W τ) := List.mem_flatMap.2 ⟨x, m, h⟩
  rcases read W std (c x m) with ⟨y, rfl, a, s⟩ | ⟨z, w, h, s, d, is⟩ <;>
    rcases read W std (c x' m') with ⟨y', rfl, a', s'⟩ | ⟨z', w', h', s', d', is'⟩
  · obtain ⟨u, hu, k⟩ := Graupel.Sha.found W std.1 a a' (fun k => ne (congrArg _ k)) e
    exact .inl ⟨_, into m (s ▸ (List.mem_product.1 hu).1), _, into m' (s' ▸ (List.mem_product.1 hu).2), k⟩
  · obtain ⟨u, hu, k⟩ := mixed W std a h' (e.trans d')
    exact .inl ⟨_, into m (s ▸ hu), _, into m' s', k⟩
  · obtain ⟨u, hu, k⟩ := mixed W std a' h (e.symm.trans d)
    exact .inl ⟨_, into m' (s' ▸ hu), _, into m s, k⟩
  by_cases same : hashBytes w = hashBytes w'
  swap; · exact .inl ⟨_, into m s, _, into m' s', same, Graupel.Sha.fix_inj (d.symm.trans (e.trans d'))⟩
  have home {x z} (m : x ∈ l) (is : x = .inr z ∨ ∃ t n, x = .inl (.sharing T.toPublished t n) ∧ z = .group T.toPublished t n (τ T.toPublished))
      {pub t n h} (g : z = RunInput.group pub t n h) : pub = T.toPublished := by
    rcases is with rfl | ⟨_, _, -, rfl⟩
    exacts [((c _ m).2 _ _ _ _ g).1, by cases g; rfl]
  obtain rfl : z = z' := (Hash.run_separates τ z z' w h w' h' same).elim id fun ⟨_, _, _, _, _, g, g', _⟩ => by
    rw [g, g', home m is g, home m' is' g']
  rcases is with rfl | ⟨t, n, rfl, g⟩ <;> rcases is' with rfl | ⟨t', n', rfl, g'⟩
  · exact (ne rfl).elim
  · exact .inr ((c _ m).2 _ _ _ _ g').2
  · exact .inr ((c _ m').2 _ _ _ _ g).2
  · cases g.symm.trans g'; exact (ne rfl).elim
theorem odds_add {f g g' : α → Bool} {c : Closed α} (h : Leaves (fun a => f a → g a ∨ g' a) c) :
    odds (f <$> c) ≤ odds (g <$> c) + odds (g' <$> c) := by
  unfold odds
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  induction c with
  | ret a =>
    show PMF.pure (f a) true ≤ PMF.pure (g a) true + PMF.pure (g' a) true
    cases e : f a
    · simp
    · rcases h e with u | u <;> simp [u]
  | draw d k ih =>
    show (d.bind _) true ≤ (d.bind _) true + (d.bind _) true
    simp only [PMF.bind_apply]
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun b => (mul_le_mul_right (ih b (h b)) _).trans_eq (mul_add ..)
  | ask x => exact x.elim
attribute [local irreducible] traced Layer.run in
theorem step : Step := fun E L M F C A W τ s std small short => by
  refine ⟨?_, fun law => ?_⟩
  · rw [collision_eq, finder, stray, Reshare.collision, Graupel.Sha.collision, Functor.map_map, Functor.map_map]
    refine odds_add ((leaves_traced (τ := τ) C A small short).mono ?_)
    rintro ⟨_, l⟩ ⟨T, rfl, c⟩ h
    obtain ⟨x, hx, ne, same⟩ := of_decide_eq_true h
    obtain ⟨m, m'⟩ := List.mem_product.1 (List.mem_of_find?_eq_some hx)
    have hit {u u'} (a : u ∈ tableString (s T.toPublished) :: l.flatMap (strings W τ))
        (b : u' ∈ tableString (s T.toPublished) :: l.flatMap (strings W τ)) (k : u ≠ u' ∧ sha3 64 u = sha3 64 u') :
        ∃ y ∈ (let l := tableString (s T.toPublished) :: l.flatMap (strings W τ)
          (l ×ˢ l).find? fun z => z.1 ≠ z.2 ∧ sha3 64 z.1 = sha3 64 z.2), y.1 ≠ y.2 ∧ sha3 64 y.1 = sha3 64 y.2 := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun z : Bytes × Bytes =>
        decide (z.1 ≠ z.2 ∧ sha3 64 z.1 = sha3 64 z.2))).2 ⟨(u, u'), List.mem_product.2 ⟨a, b⟩, decide_eq_true k⟩)
      have ok := List.find?_some hz
      exact ⟨z, hz, of_decide_eq_true ok⟩
    rcases found W std c m m' ne same with ⟨u, a, u', b, k⟩ | ⟨v, k, a, e⟩
    · exact .inl (decide_eq_true (hit (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ b) k))
    by_cases law : (s T.toPublished).length < 2 ^ 61 ∧ τ T.toPublished = fix 64 (sha3 64 (tableString (s T.toPublished)))
    swap; · exact .inr (decide_eq_true ⟨⟨v, k, a, e⟩, law⟩)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (c _ a).1
    refine .inl (decide_eq_true (hit (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, a, by simp [strings, hw]⟩)) List.mem_cons_self
      ⟨run_other hw (.inr rfl) ?_, Graupel.Sha.fix_inj ((std.2.1 _ _ hw).symm.trans (e.trans law.2))⟩))
    simp only [List.forall_mem_cons]
    exact ⟨by decide, law.1, by simp⟩
  · refine le_antisymm ((Graupel.Sha.odds_le (g := fun _ => false) (Leaves.of_forall (fun y h => ((of_decide_eq_true h).2 (law _)).elim) _)).trans_eq ?_)
      ENNReal.toReal_nonneg
    generalize traced M F C A = p
    unfold odds
    rw [ENNReal.toReal_eq_zero_iff]
    left
    induction p with
    | ret a => show PMF.pure false true = 0; simp
    | draw d k ih => show (d.bind _) true = 0; simp only [PMF.bind_apply]; exact ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero_of_right _ (ih b)
    | ask x => exact x.elim
end Refine.GraupelReshare.Sha
