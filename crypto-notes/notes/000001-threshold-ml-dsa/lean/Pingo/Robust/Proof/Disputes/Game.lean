import Pingo.Robust.Proof.Disputes.Referee
import RobustTools.Proof.Certificates
/-! Under logged signatures each signed text is true of a question on which its honest signer stands. -/
noncomputable section
namespace Pingo.Robust.Proof
open Pair Pair.World Finset Function Classical Common
open Adaptive.Records (Scheme)
open RobustTools.Proof.Signed (logged mem_service forger_map)
namespace Disputes
variable {N : ℕ} {S : Setting N} {W : World S} {Γ : Scheme} {G : Type} {RG : G → Type} {E : Env G RG}

/-- Two questions with a claim have one digest. -/
def Twice (l : List (S.Question × Bool)) : Prop := ∃ q q', q ≠ q' ∧ S.digest q = S.digest q' ∧ (∃ e, (q, e) ∈ l) ∧ ∃ e, (q', e) ∈ l
theorem Twice.mono {l l' : List (S.Question × Bool)} (h : Twice l) (e : l ⊆ l') : Twice l' :=
  let ⟨q, q', ne, d, ⟨_, a⟩, _, b⟩ := h; ⟨q, q', ne, d, ⟨_, e a⟩, _, e b⟩
/-- The text says what an honest end holds on a question with its claim. -/
def Truthful (o : Option W.Record) (l : List (S.Question × Bool)) : Text N S.Dg S.Val → Prop
  | .claim _ _ e D => ∃ q, (q, e) ∈ l ∧ S.digest q = D
  | .last _ _ e D k t => ∃ q, (q, e) ∈ l ∧ S.digest q = D ∧ ∃ r ∈ o, t = S.term q k (r.own q e (S.place q k))
  | .other _ => True
theorem Truthful.mono {o o' : Option W.Record} {l l' : List (S.Question × Bool)} (d : ∀ r ∈ o, r ∈ o') (e : l ⊆ l') :
    ∀ {x}, Truthful o l x → Truthful o' l' x
  | .claim .., ⟨q, a, b⟩ => ⟨q, e a, b⟩
  | .last .., ⟨q, a, b, r, c, t⟩ => ⟨q, e a, b, r, d r c, t⟩
  | .other _, _ => trivial

structure Inv (s : W.State) (b : Γ.Book N) : Prop where
  shown : ∀ j ∈ b.shown, j ∈ W.corrupt
  signed : ∀ y ∈ b.signed, ∃ x, y.2 = W.code x ∧ Truthful s.record s.claimed x
  stands : ∀ x ∈ s.claimed, ∃ r ∈ s.record, r.Stands x.1 x.2
  passed : s.passed ⊆ s.claimed
  fallen : ∀ x ∈ s.passed, S.party x.1 (!x.2) ∉ W.corrupt → (∃ r ∈ s.record, ¬ r.Ok) ∨ Twice s.claimed

theorem mem_sign {l m u r} (h : r ∈ (lawWith (logged Γ N E) (service (RG := RG) (.sign l m)) u).support) :
    r.2.1 = { u.1 with signed := (l, m) :: u.1.signed } := by
  obtain ⟨y, hy, rfl⟩ := mem_service h
  obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy
  rfl
theorem mem_check {l m σ u r} (h : r ∈ (lawWith (logged Γ N E) (service (RG := RG) (.check l m σ)) u).support) :
    r.2 = u ∧ (r.1 → l ∉ u.1.shown → (l, m) ∈ u.1.signed) := by
  obtain ⟨y, hy, rfl⟩ := mem_service h
  obtain rfl := mem_lawWith_pure.1 hy
  exact ⟨rfl, fun k no => by_contra fun c => k.2 ⟨trivial, k.1, no, c⟩⟩

variable (inj : Injective W.code) {s : W.State} {b : Γ.Book N} {r : W.Record}
include inj in
/-- A text that passes under the key of an honest party is true. -/
theorem Inv.passes (i : Inv s b) {l : Fin N} {x} (hl : l ∉ W.corrupt) (h : l ∉ b.shown → (l, W.code x) ∈ b.signed) :
    Truthful s.record s.claimed x := by
  obtain ⟨x', e, t⟩ := i.signed _ (h fun k => hl (i.shown l k))
  exact inj e ▸ t
theorem Inv.stand (i : Inv s b) (hr : r ∈ s.record) {q e} (h : (q, e) ∈ s.claimed) : r.Stands q e := by
  obtain ⟨r', hr', k⟩ := i.stands _ h
  exact Option.mem_unique hr' hr ▸ k
theorem Inv.sign (i : Inv s b) {l x} (t : Truthful s.record s.claimed x) : Inv s { b with signed := (l, W.code x) :: b.signed } :=
  { i with signed := fun y hy => (List.mem_cons.1 hy).elim (fun e => ⟨x, e ▸ rfl, t⟩) (i.signed y) }
theorem Inv.claim (i : Inv s b) (hr : r ∈ s.record) {q e} (h : r.Stands q e) : Inv { s with claimed := (q, e) :: s.claimed } b where
  shown := i.shown
  signed y hy := (i.signed y hy).imp fun _ k => ⟨k.1, k.2.mono (fun _ => id) (List.subset_cons_self ..)⟩
  stands x hx := (List.mem_cons.1 hx).elim (fun e => ⟨r, hr, e ▸ h⟩) (i.stands x)
  passed _ h := List.mem_cons_of_mem _ (i.passed h)
  fallen x hx k := (i.fallen x hx k).imp_right (·.mono (List.subset_cons_self ..))
/-- A record that is named stays. -/
theorem Inv.name (i : Inv s b) (r : W.Record) : Inv { s with record := s.record.or (some r) } b :=
  have keep (r') (h : r' ∈ s.record) : r' ∈ s.record.or (some r) := by rw [Option.mem_def.1 h]; rfl
  { i with
    signed := fun y hy => (i.signed y hy).imp fun _ k => ⟨k.1, k.2.mono keep fun _ => id⟩
    stands := fun x hx => (i.stands x hx).imp fun _ k => ⟨keep _ k.1, k.2⟩
    fallen := fun x hx k => (i.fallen x hx k).imp_left fun h => h.imp fun _ k => ⟨keep _ k.1, k.2⟩ }
/-- Two honest ends with the same leaves never both stand on one question. -/
theorem not_both (ok : r.Ok) {q e} (h : r.Stands q e) (h' : r.Stands q !e) : False := by
  have both (h : r.Stands q false) (h' : r.Stands q true) : False :=
    (named N r.setting q h.2.1).2 _ ⟨h.2.2, (show r.own q true = r.own q false from (ok _ h.1 _ h'.1).symm) ▸ h'.2.2⟩
  cases e
  exacts [both h h', both h' h]
include inj in
theorem Inv.pass (i : Inv s b) (hr : r ∈ s.record) {q e} (h : (q, e) ∈ s.claimed)
    (far : S.party q (!e) ∉ b.shown → (S.party q !e, W.claim q !e) ∈ b.signed) : Inv { s with passed := (q, e) :: s.passed } b :=
  { i with
    passed := List.cons_subset.2 ⟨h, i.passed⟩
    fallen := fun x hx k => by
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨q', m, d⟩ := i.passes inj k far
        exact (Classical.em r.Ok).symm.imp (⟨r, hr, ·⟩) fun ok =>
          ⟨q', q, fun c => not_both ok (i.stand hr h) (c ▸ i.stand hr m :), d, ⟨_, m⟩, _, h⟩
      · exact i.fallen x hx k }

include inj in
theorem keeps_ends (x : Step (S := S) Γ) (hs : r ∈ s.record) (u : Γ.Book N × E.σ) (i : Inv s u.1) :
    ∀ z ∈ (lawWith (logged Γ N E) (W.ends r x s) u).support, Inv z.1.2 z.2.1 := by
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

include inj in
/-- Each act of the parties keeps the invariant. -/
theorem keeps (x : G ⊕ W.Act Γ) (s : W.State) (u : Γ.Book N × E.σ) (i : Inv s u.1) :
    ∀ z ∈ (lawWith (logged Γ N E) (W.parties x s) u).support, Inv z.1.2 z.2.1 := by
  intro r hr
  rcases x with y | _ | j | r' | x | ⟨j, x⟩ <;> simp only [parties] at hr
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((lawWith_call (h := logged Γ N E) (.inl y) u).symm ▸ hz :
      z ∈ (logged Γ N E (.inl y) u).support)
    exact i
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨y, hy, rfl⟩ := mem_service hz
    obtain rfl := mem_lawWith_pure.1 hy
    exact i
  · split_ifs at hr with h
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
      obtain ⟨y, hy, rfl⟩ := mem_service hz
      obtain rfl := mem_lawWith_pure.1 hy
      exact { i with shown := fun j' k => k.elim (fun e => e ▸ h) (i.shown j') }
    · obtain rfl := mem_lawWith_pure.1 hr; exact i
  · obtain rfl := mem_lawWith_pure.1 hr; exact i.name r'
  · rcases hs : s.record with _ | r' <;> rw [hs] at hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact i
    · exact keeps_ends inj x hs u i r hr
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    rw [mem_sign hz]
    exact i.sign trivial

/-- The events of the game, on the result of a run. -/
def Falls (y : Cert S Γ × W.State × Prop) : Prop := ∃ r ∈ y.2.1.record, r.Ok ∧ ∃ x ∈ y.2.1.passed, S.party x.1 (!x.2) ∉ W.corrupt
def Frames (y : Cert S Γ × W.State × Prop) : Prop := ∃ r ∈ y.2.1.record, y.2.2 ∧ r.Names y.1 ∧ S.party y.1.q y.1.e ∉ W.corrupt
def Clashes (y : Cert S Γ × W.State × Prop) : Prop :=
  (∃ q q', q ≠ q' ∧ S.digest q = S.digest q' ∧ ∀ x ∈ [q, q'], x = y.1.q ∨ ∃ e, (x, e) ∈ y.2.1.claimed) ∨
    ∃ r ∈ y.2.1.record, Clash (W.hashes r.sid (S.pair y.1.q)) (r.own y.1.q y.1.e) S.depth (S.place y.1.q y.1.k) y.1.o

variable (B : Prog (G ⊕ W.Act Γ) (Two RG fun _ => Answer S Γ) (Cert S Γ))
include inj in
/-- In a logged run a fallen gate and a false name each come with a clash. -/
theorem play_clash : ∀ y ∈ ((Γ.beside N True E).law (W.play B)).support, Falls y ∨ Frames y → Clashes y := by
  intro y hy bad
  obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  obtain ⟨b, hb, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  obtain ⟨⟨⟨c, s⟩, u⟩, hz, hr⟩ := mem_lawWith_seq.1 hr
  have i₀ : Inv (W := W) ⟨none, [], []⟩ (⟨k, [], ∅⟩ : Γ.Book N) :=
    ⟨fun _ h => absurd h (Set.notMem_empty _), nofun, nofun, nofun, nofun⟩
  have i : Inv s u.1 := lawWith_serve_inv (Inv := fun s (u : Γ.Book N × E.σ) => Inv s u.1) (keeps inj) B (t := (_, e)) i₀ _ hz
  obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  rcases bad with ⟨r, hr, ok, x, hx, honest⟩ | ⟨r, hr, pass, ⟨-, -, opens, ne⟩, honest⟩
  · obtain ⟨q, q', ne, d, a, a'⟩ := (i.fallen x hx honest).resolve_left fun ⟨r', hr', no⟩ => no (Option.mem_unique hr hr' ▸ ok)
    exact .inl ⟨q, q', ne, d, List.forall_mem_cons.2 ⟨.inr a, List.forall_mem_singleton.2 (.inr a')⟩⟩
  · obtain ⟨q, m, d, r', hr', t⟩ := i.passes inj honest ((mem_check hv).2 pass)
    obtain rfl := Option.mem_unique hr hr'
    by_cases e : q = c.q
    · subst e
      have root : W.hashes r.sid (S.pair c.q) (built (W.hashes r.sid (S.pair c.q)) (r.own c.q c.e) S.depth 0) = r.root (S.pair c.q) :=
        (i.stand hr m).2.2.1
      exact .inr ⟨r, hr, (opens_clash _ _ (root ▸ opens)).resolve_left fun k => ne (by rw [k, t])⟩
    · exact .inl ⟨q, c.q, e, d, List.forall_mem_cons.2 ⟨.inr ⟨_, m⟩, List.forall_mem_singleton.2 (.inl rfl)⟩⟩

include inj in
theorem bounded (φ : Cert S Γ × W.State × Prop → Prop) (h : ∀ y, φ y → Falls y ∨ Frames y) :
    (Γ.beside N False E).Pr (φ <$> W.play B) ≤ W.bound B E := by
  refine ((Adaptive.Records.logged G RG Γ N E).1 _).trans ?_
  rw [bound, add_comm, sum_congr rfl fun j _ => congrArg _ (forger_map _ φ (fun _ => True) j)]
  exact add_le_add_right (Env.pr_mono_map _ _ fun y hy k => play_clash inj B y hy (h y k)) _

/-! ## The count of signatures -/
/-- The calls that sign. -/
abbrev signing : G ⊕ Γ.Call N → Bool := fun | .inr (.sign ..) => true | _ => false
theorem parties_calls (x : G ⊕ W.Act Γ) (s : W.State) : (W.parties (RG := RG) x s).Calls signing x.isRight.toNat := by
  have one {α : Type} (j m) (f : Option Γ.Sig → α) : (f <$> service (RG := RG) (N := N) (.sign j m)).Calls signing 1 := ⟨le_rfl, fun _ => trivial⟩
  rcases x with y | _ | j | r | x | ⟨j, x⟩ <;> simp only [parties]
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · split_ifs
    exacts [⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
  · trivial
  · rcases s.record with _ | r
    · trivial
    rcases x with q | ⟨q, e, σ⟩ | _ | _ <;> simp only [Option.elim_some, ends]
    · split_ifs
      exacts [one .., trivial]
    · refine ⟨Nat.zero_le _, fun ok => ?_⟩
      change Prog.Calls _ (ite _ _ _) 1
      split_ifs
      exacts [trivial, one .., trivial]
    · trivial
    · split_ifs
      exacts [one .., trivial]
  · exact one ..
end Disputes

theorem gates : Gates := fun _ _ _ _ _ _ _ B inj => Disputes.bounded inj B _ fun _ h => .inl h
theorem certificates : Certificates := fun _ _ _ _ _ _ _ B inj => Disputes.bounded inj B _ fun _ h => .inr h
theorem signatures : Signatures := fun N _ W Γ G RG B n hn => by
  have one : (B.serve W.parties ⟨none, [], []⟩).Calls Disputes.signing (1 * n) :=
    Prog.Calls.serve (fun x s => by rw [one_mul]; exact Disputes.parties_calls x s) hn _
  rw [one_mul] at one
  have all : (W.play B).Calls Disputes.signing (n + 0) := one.bind fun _ => ⟨le_rfl, fun _ => trivial⟩
  exact Prog.Calls.of_le (fun x => by rcases x with _ | x <;> [skip; cases x] <;> exact id) all

end Pingo.Robust.Proof
