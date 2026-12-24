import Pingo.Robust.Statement.Many
import Pingo.Robust.Proof.Disputes.Game
/-! Under logged signatures each signed text is true of a question on which its honest signer stands, under the record of this question. -/
noncomputable section
namespace Pingo.Robust.Proof.Many
open Pair Pair.World Finset Function Classical Common Disputes
open Adaptive.Records (Scheme)
open RobustTools.Proof.Signed (logged mem_service forger_map)
variable {N : ℕ} {S : Setting N} {W : World S} {Γ : Scheme} {G K : Type} {RG : G → Type} {E : Env G RG}

/-- The text says what an honest end holds on a question with its claim, where `o q` is the record of the question `q`. -/
def Holds (o : S.Question → Option W.Record) (l : List (S.Question × Bool)) : Text N S.Dg S.Val → Prop
  | .claim _ _ e D => ∃ q, (q, e) ∈ l ∧ S.digest q = D
  | .last _ _ e D k t => ∃ q, (q, e) ∈ l ∧ S.digest q = D ∧ ∃ r ∈ o q, t = S.term q k (r.own q e (S.place q k))
  | .other _ => True
theorem Holds.mono {o o' : S.Question → Option W.Record} {l l' : List (S.Question × Bool)} (d : ∀ q, ∀ r ∈ o q, r ∈ o' q) (e : l ⊆ l') :
    ∀ {x}, Holds o l x → Holds o' l' x
  | .claim .., ⟨q, a, b⟩ => ⟨q, e a, b⟩
  | .last .., ⟨q, a, b, r, c, t⟩ => ⟨q, e a, b, r, d q r c, t⟩
  | .other _, _ => trivial

/-- The invariant of a logged run, with one record for each question. -/
structure Kept (o : S.Question → Option W.Record) (s : W.State) (b : Γ.Book N) : Prop where
  shown : ∀ j ∈ b.shown, j ∈ W.corrupt
  signed : ∀ y ∈ b.signed, ∃ x, y.2 = W.code x ∧ Holds o s.claimed x
  stands : ∀ x ∈ s.claimed, ∃ r ∈ o x.1, r.Stands x.1 x.2
  passed : s.passed ⊆ s.claimed
  fallen : ∀ x ∈ s.passed, S.party x.1 (!x.2) ∉ W.corrupt → (∃ r ∈ o x.1, ¬ r.Ok) ∨ Twice s.claimed

variable (inj : Injective W.code) {o o' : S.Question → Option W.Record} {s : W.State} {b : Γ.Book N} {r : W.Record} {q : S.Question} {e : Bool}
include inj in
/-- A text that passes under the key of an honest party is true. -/
theorem Kept.passes (i : Kept o s b) {l : Fin N} {x} (hl : l ∉ W.corrupt) (h : l ∉ b.shown → (l, W.code x) ∈ b.signed) : Holds o s.claimed x := by
  obtain ⟨x', e, t⟩ := i.signed _ (h fun k => hl (i.shown l k))
  exact inj e ▸ t
theorem Kept.stand (i : Kept o s b) (hr : r ∈ o q) (h : (q, e) ∈ s.claimed) : r.Stands q e := by
  obtain ⟨r', hr', k⟩ := i.stands _ h
  exact Option.mem_unique hr' hr ▸ k
theorem Kept.sign (i : Kept o s b) {l x} (t : Holds o s.claimed x) : Kept o s { b with signed := (l, W.code x) :: b.signed } :=
  { i with signed := fun y hy => (List.mem_cons.1 hy).elim (fun e => ⟨x, e ▸ rfl, t⟩) (i.signed y) }
theorem Kept.claim (i : Kept o s b) (hr : r ∈ o q) (h : r.Stands q e) : Kept o { s with claimed := (q, e) :: s.claimed } b where
  shown := i.shown
  signed y hy := (i.signed y hy).imp fun _ k => ⟨k.1, k.2.mono (fun _ _ => id) (List.subset_cons_self ..)⟩
  stands x hx := (List.mem_cons.1 hx).elim (fun e => ⟨r, e ▸ hr, e ▸ h⟩) (i.stands x)
  passed _ h := List.mem_cons_of_mem _ (i.passed h)
  fallen x hx k := (i.fallen x hx k).imp_right (·.mono (List.subset_cons_self ..))
/-- Records that are named stay. -/
theorem Kept.more (i : Kept o s b) (keep : ∀ q, ∀ r ∈ o q, r ∈ o' q) : Kept o' s b :=
  { i with
    signed := fun y hy => (i.signed y hy).imp fun _ k => ⟨k.1, k.2.mono keep fun _ => id⟩
    stands := fun x hx => (i.stands x hx).imp fun _ k => ⟨keep _ _ k.1, k.2⟩
    fallen := fun x hx k => (i.fallen x hx k).imp_left fun h => h.imp fun _ k => ⟨keep _ _ k.1, k.2⟩ }
include inj in
theorem Kept.pass (i : Kept o s b) (hr : r ∈ o q) (h : (q, e) ∈ s.claimed)
    (far : S.party q (!e) ∉ b.shown → (S.party q !e, W.claim q !e) ∈ b.signed) : Kept o { s with passed := (q, e) :: s.passed } b :=
  { i with
    passed := List.cons_subset.2 ⟨h, i.passed⟩
    fallen := fun x hx k => by
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨q', m, d⟩ := i.passes inj k far
        exact (Classical.em r.Ok).symm.imp (⟨r, hr, ·⟩) fun ok =>
          ⟨q', q, fun c => not_both ok (i.stand hr h) (i.stand hr (c ▸ m :)), d, ⟨_, m⟩, _, h⟩
      · exact i.fallen x hx k }

include inj in
theorem kept_ends (x : Step (S := S) Γ) (hs : r ∈ o x.question) (u : Γ.Book N × E.σ) (i : Kept o s u.1) :
    ∀ z ∈ (lawWith (logged Γ N E) (W.ends r x s) u).support, Kept o z.1.2 z.2.1 := by
  intro z hz
  rcases x with q | ⟨q, e, σ⟩ | ⟨q, e, n, a⟩ | ⟨q, e, k⟩ <;> simp only [ends] at hz
  · split_ifs at hz with h
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hz
      rw [mem_sign hw]
      exact (i.claim hs h).sign ⟨q, List.mem_cons_self, rfl⟩
    · obtain rfl := mem_lawWith_pure.1 hz; exact i
  · obtain ⟨c, hc, hz⟩ := mem_lawWith_seq.1 hz
    obtain ⟨k, pass⟩ := mem_check hc
    rw [k] at hz
    split_ifs at hz with h he
    · obtain rfl := mem_lawWith_pure.1 hz
      exact i.pass inj hs (h.2.1 he) (pass h.2.2)
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hz
      rw [mem_sign hw]
      exact ((i.claim hs h.1).pass inj hs List.mem_cons_self (pass h.2.2)).sign ⟨q, List.mem_cons_self, rfl⟩
    · obtain rfl := mem_lawWith_pure.1 hz; exact i
  · obtain rfl := mem_lawWith_pure.1 hz; exact i
  · split_ifs at hz with h
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hz
      rw [mem_sign hw]
      exact i.sign ⟨q, i.passed h.1, rfl, r, hs, rfl⟩
    · obtain rfl := mem_lawWith_pure.1 hz; exact i

variable (kid : S.Question → K)
include inj in
/-- Each act of the parties keeps the invariant. -/
theorem kept (x : G ⊕ K × W.Act Γ) (s : (K → Option W.Record) × W.State) (u : Γ.Book N × E.σ) (i : Kept (s.1 ∘ kid) s.2 u.1) :
    ∀ z ∈ (lawWith (logged Γ N E) (W.lasting kid x s) u).support, Kept (z.1.2.1 ∘ kid) z.1.2.2 z.2.1 := by
  intro r hr
  rcases x with y | ⟨κ, _ | j | r' | x | ⟨j, x⟩⟩ <;> simp only [lasting, parties] at hr
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((lawWith_call (h := logged Γ N E) (.inl y) u).symm ▸ hz :
      z ∈ (logged Γ N E (.inl y) u).support)
    exact i
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hz
    obtain ⟨y, hy, rfl⟩ := mem_service hw
    obtain rfl := mem_lawWith_pure.1 hy
    exact i
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    split_ifs at hz with h
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hz
      obtain ⟨y, hy, rfl⟩ := mem_service hw
      obtain rfl := mem_lawWith_pure.1 hy
      exact { i with shown := fun j' k => k.elim (fun e => e ▸ h) (i.shown j') }
    · obtain rfl := mem_lawWith_pure.1 hz; exact i
  · obtain rfl := mem_lawWith_pure.1 hr
    refine i.more fun q r h => ?_
    by_cases c : kid q = κ
    · subst c
      simp only [comp_apply, update_self, show s.1 (kid q) = some r from h]
      rfl
    · simpa only [comp_apply, update_of_ne c] using h
  · rcases hs : s.1 (kid x.question) with _ | r' <;> rw [hs] at hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact i
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
      exact kept_ends inj x hs u i z hz
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hz
    rw [mem_sign hw]
    exact i.sign trivial

/-- The events of the game, on the result of a run. -/
def Harms (y : Cert S Γ × ((K → Option W.Record) × W.State) × Prop) : Prop :=
  (∃ x ∈ y.2.1.2.passed, ∃ r ∈ y.2.1.1 (kid x.1), r.Ok ∧ S.party x.1 (!x.2) ∉ W.corrupt) ∨
    ∃ r ∈ y.2.1.1 (kid y.1.q), y.2.2 ∧ r.Names y.1 ∧ S.party y.1.q y.1.e ∉ W.corrupt
def Clashing (y : Cert S Γ × ((K → Option W.Record) × W.State) × Prop) : Prop :=
  (∃ q q', q ≠ q' ∧ S.digest q = S.digest q' ∧ ∀ x ∈ [q, q'], x = y.1.q ∨ ∃ e, (x, e) ∈ y.2.1.2.claimed) ∨
    ∃ r ∈ y.2.1.1 (kid y.1.q), Clash (W.hashes r.sid (S.pair y.1.q)) (r.own y.1.q y.1.e) S.depth (S.place y.1.q y.1.k) y.1.o

include inj in
/-- In a logged run a fallen gate and a false name each come with a clash. -/
theorem plays_clash (B : Prog (G ⊕ K × W.Act Γ) (Two RG fun _ => Answer S Γ) (Cert S Γ)) :
    ∀ y ∈ ((Γ.beside N True E).law (W.plays kid B)).support, Harms kid y → Clashing kid y := by
  intro y hy bad
  obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  obtain ⟨b, hb, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  obtain ⟨⟨⟨c, s⟩, u⟩, hz, hr⟩ := mem_lawWith_seq.1 hr
  have i₀ : Kept (W := W) ((fun _ => none) ∘ kid) ⟨none, [], []⟩ (⟨k, [], ∅⟩ : Γ.Book N) :=
    ⟨fun _ h => absurd h (Set.notMem_empty _), nofun, nofun, nofun, nofun⟩
  have i : Kept (s.1 ∘ kid) s.2 u.1 := lawWith_serve_inv (Inv := fun s (u : Γ.Book N × E.σ) => Kept (s.1 ∘ kid) s.2 u.1) (kept inj kid) B
    (s := (fun _ => none, ⟨none, [], []⟩)) (t := (_, e)) i₀ _ hz
  obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  rcases bad with ⟨x, hx, r, hr, ok, honest⟩ | ⟨r, hr, pass, ⟨-, -, opens, ne⟩, honest⟩
  · obtain ⟨q, q', ne, d, a, a'⟩ := (i.fallen x hx honest).resolve_left fun ⟨r', hr', no⟩ => no (Option.mem_unique hr hr' ▸ ok)
    exact .inl ⟨q, q', ne, d, List.forall_mem_cons.2 ⟨.inr a, List.forall_mem_singleton.2 (.inr a')⟩⟩
  · obtain ⟨q, m, d, r', hr', t⟩ := i.passes inj honest ((mem_check hv).2 pass)
    by_cases e : q = c.q
    · subst e
      obtain rfl := Option.mem_unique hr hr'
      have root : W.hashes r.sid (S.pair c.q) (built (W.hashes r.sid (S.pair c.q)) (r.own c.q c.e) S.depth 0) = r.root (S.pair c.q) :=
        (i.stand hr m).2.2.1
      exact .inr ⟨r, hr, (opens_clash _ _ (root ▸ opens)).resolve_left fun k => ne (by rw [k, t])⟩
    · exact .inl ⟨q, c.q, e, d, List.forall_mem_cons.2 ⟨.inr ⟨_, m⟩, List.forall_mem_singleton.2 (.inl rfl)⟩⟩

theorem lasting : Pair.Lasting := by
  intro N S W Γ G K RG E kid B inj
  refine ((Adaptive.Records.logged G RG Γ N E).1 _).trans ?_
  rw [harms, add_comm, sum_congr rfl fun j _ => congrArg _ (forger_map _ _ (fun _ => True) j)]
  exact add_le_add_right (Env.pr_mono_map _ _ fun y hy k => plays_clash inj kid B y hy k) _

/-! ## The count of signatures -/
theorem ends_calls (r : W.Record) (x : Step (S := S) Γ) (s : W.State) : (W.ends (RG := RG) r x s).Calls signing 1 := by
  rcases x with q | ⟨q, e, σ⟩ | _ | _ <;> simp only [ends]
  · split_ifs
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · refine ⟨Nat.zero_le _, fun ok => ?_⟩
    change Prog.Calls _ (ite _ _ _) 1
    split_ifs
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩, trivial]
  · trivial
  · split_ifs
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem lasting_calls (x : G ⊕ K × W.Act Γ) (s) : (W.lasting (RG := RG) kid x s).Calls signing x.isRight.toNat := by
  rcases x with y | ⟨κ, _ | j | r | x | ⟨j, x⟩⟩ <;> simp only [World.lasting]
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact (parties_calls (.inr .keys) s.2).map
  · exact (parties_calls (.inr (.secret j)) s.2).map
  · trivial
  · rcases s.1 (kid x.question) with _ | r
    exacts [trivial, (ends_calls r x s.2).map]
  · exact (parties_calls (.inr (.other j x)) s.2).map

theorem signaturesMany : Pair.SignaturesMany := fun N _ W Γ G K RG kid B n hn => by
  have one : (B.serve (W.lasting kid) (fun _ => none, ⟨none, [], []⟩)).Calls signing (1 * n) :=
    Prog.Calls.serve (fun x s => by rw [one_mul]; exact lasting_calls kid x s) hn _
  rw [one_mul] at one
  have all : (W.plays kid B).Calls signing (n + 0) := one.bind fun _ => ⟨le_rfl, fun _ => trivial⟩
  exact Prog.Calls.of_le (fun x => by rcases x with _ | x <;> [skip; cases x] <;> exact id) all

end Pingo.Robust.Proof.Many
