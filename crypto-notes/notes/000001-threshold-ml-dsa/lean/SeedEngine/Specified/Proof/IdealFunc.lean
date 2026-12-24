import SeedEngine.Specified.Proof.WorkCountsReads
import SeedEngine.Keyed.Proof.Base
import Common.Tools.OracleTable
/-! The functionality reads the known streams under one name in a call, and this name is the answer to an earlier call for names. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common Finset Function Classical Setting
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching)

/-- The code of the functionality on both sides. -/
abbrev both : (c : G.Both) → G.Func → Prog G.Hash (Hash.Ans G) (Both.Ans G c × G.Func) :=
  fun | .inl c => user X c | .inr c => adversary M c

/-- The name on which a party stands in a run that goes on. -/
def standName (s : G.Func) (i : G.H) (n : ℕ) : Option G.Dg :=
  match s.stand i n with
  | .joined rid | .going rid _ => some rid
  | _ => none

/-- The program in the record of a name, with the name. -/
def recorded (s : G.Func) (rid : G.Dg) : Option (G.Program × G.Dg) := (s.records rid).map fun B => (B.req.prog, rid)

/-- The program and the name whose streams a call reads. -/
def readsAt (s : G.Func) : G.Both → Option (G.Program × G.Dg)
  | .inl (.peek i n _) => s.went i n
  | .inr (.show rid _) | .inr (.spoil rid) => recorded s rid
  | .inr (.enter i n ..) | .inr (.judge i n (some _)) => (standName s i n).bind (recorded s)
  | _ => none

/-- The state with other known streams. -/
abbrev knowing (s : G.Func) (k : Option (G.Program → G.Dg → G.Sets → G.Stream)) : G.Func := { s with known := k }

variable {X M}

/-- **Locality of the functionality.** A call that names no streams reads them at `readsAt` only. -/
theorem both_local {c : G.Both} (hc : ∀ k, c ≠ .inr (.fix k)) (s : G.Func) (k k' : Option (G.Program → G.Dg → G.Sets → G.Stream))
    (hk : k.isSome = k'.isSome) (h : ∀ y, readsAt s c = some y → (knowing s k).streams y.1 y.2 = (knowing s k').streams y.1 y.2) :
    (fun r => (r.1, knowing r.2 k')) <$> both X M c (knowing s k) = both X M c (knowing s k') := by
  rcases c with c | c
  · cases c with
    | store a l v y => rfl
    | give i n y => rfl
    | result i n => rfl
    | draw i =>
      simp only [user, hk]
      split_ifs
      · simp only [Functor.map_map]
      · rfl
    | start i x priv =>
      simp only [user]
      cases X.parse x with
      | none => rfl
      | some y =>
        dsimp only
        split_ifs
        · simp only [map_bind, map_pure]
          refine congrArg _ (funext fun rid => ?_)
          split_ifs <;> rfl
        · rfl
    | peek i n late =>
      simp only [user, map_pure]
      cases e : s.went i n with
      | none => rfl
      | some y => simp only [Option.bind_some, h y e]
  · cases c with
    | fix k => exact absurd rfl (hc k)
    | hash z => simp only [adversary, Functor.map_map]
    | points => rfl
    | go i n =>
      simp only [adversary, map_pure]
      repeat' split
      all_goals rfl
    | name rid e =>
      simp only [adversary, map_pure]
      repeat' split
      all_goals rfl
    | «show» rid places =>
      simp only [adversary, map_pure]
      cases e : s.records rid with
      | none => rfl
      | some B => simp only [h (B.req.prog, rid) (by simp [readsAt, recorded, e])]
    | spoil rid =>
      simp only [adversary, map_pure]
      cases e : s.records rid with
      | none => rfl
      | some B =>
        simp only [h (B.req.prog, rid) (by simp [readsAt, recorded, e])]
        split_ifs <;> rfl
    | enter i n e offset =>
      simp only [adversary]
      split
      · next rid r y hs he =>
        split
        · next B hB =>
          split
          · simp only [h (B.req.prog, rid) (by simp [readsAt, recorded, standName, hs, hB])]
            split_ifs
            · simp only [Functor.map_map]; rfl
            · rfl
          · rfl
        · rfl
      · rfl
    | judge i n o =>
      simp only [adversary, map_pure]
      split
      · next rid r g e got y hs =>
        split
        · next B hB =>
          split
          · simp only [h (B.req.prog, rid) (by simp [readsAt, recorded, standName, hs, hB])]
            split_ifs <;> rfl
          · rfl
        · rfl
      all_goals rfl

theorem streamReads : StreamReads := fun G _ X M c s => by
  let p (t : G.Program × G.Dg → G.Sets → G.Stream) : Prog G.Hash (Hash.Ans G) (Both.Ans G c × G.Func) :=
    (fun r => (r.1, knowing r.2 none)) <$> both X M c (knowing s (some fun P n => t (P, n)))
  have key (t t') (h : ∀ y, readsAt s c = some y → t y = t' y) : p t = p t' := by
    by_cases hc : ∃ k, c = .inr (.fix k)
    · obtain ⟨k, rfl⟩ := hc
      rfl
    · simp only [p]
      rw [← both_local (fun k e => hc ⟨k, e⟩) s (some fun P n => t (P, n)) (some fun P n => t' (P, n)) rfl fun y e =>
        congrArg (pick (s.hid y.2)) (h y e), Functor.map_map]
  have main : Reads (V := fun _ : G.Program × G.Dg => G.Sets → G.Stream) 1 p := by
    cases e : readsAt s c with
    | none => exact reads_congr (reads_const (p (Classical.arbitrary _))) fun t => key _ _ (by simp [e])
    | some y => exact reads_congr (reads_one y fun v => p fun _ => v) fun t => key t (fun _ => t y) fun y' e' => by rw [e] at e'; cases e'; rfl
  refine reads_congr main fun t => ?_
  cases c <;> rfl

/-! ## Names -/

/-- The name that an answer of the hash gives. -/
def nameIn : (z : G.Hash) → Hash.Ans G z → Set G.Dg
  | .name _, a => {a}
  | _, _ => ∅

/-- On each path the result meets `P` with the names in `D` and those that the calls on the path have given. -/
def Gives {α : Type} : Prog G.Hash (Hash.Ans G) α → Set G.Dg → (α → Set G.Dg → Prop) → Prop
  | .ret a, D, P => P a D
  | .draw _ k, D, P => ∀ b, Gives (k b) D P
  | .ask z k, D, P => ∀ a, Gives (k a) (D ∪ nameIn z a) P

namespace Gives
variable {α β σ Q : Type} {R : Q → Type} {p : Prog G.Hash (Hash.Ans G) α} {D : Set G.Dg} {P P' : α → Set G.Dg → Prop}

theorem bind {f : α → Prog G.Hash (Hash.Ans G) β} {P' : β → Set G.Dg → Prop} (a : Gives p D P)
    (b : ∀ x D', P x D' → Gives (f x) D' P') : Gives (p >>= f) D P' := by
  induction p generalizing D with
  | ret x => exact b _ _ a
  | draw l k ih => exact fun y => ih y (a y)
  | ask z k ih => exact fun y => ih y (a y)

theorem map {f : α → β} {P' : β → Set G.Dg → Prop} (a : Gives p D P) (b : ∀ x D', P x D' → P' (f x) D') : Gives (f <$> p) D P' :=
  bind a b

theorem mono (a : Gives p D P) (b : ∀ x D', P x D' → P' x D') : Gives p D P' := by
  simpa only [id_map] using map (f := id) a b

theorem of_leaves {L : α → Prop} (a : Common.Leaves L p) (D : Set G.Dg) : Gives p D fun x D' => L x ∧ D ⊆ D' := by
  induction p generalizing D with
  | ret x => exact ⟨a, subset_rfl⟩
  | draw l k ih => exact fun y => ih y (a y) D
  | ask z k ih => exact fun y => (ih y (a y) _).mono fun _ _ h => ⟨h.1, Set.subset_union_left.trans h.2⟩

theorem and (a : Gives p D P) (b : Gives p D P') : Gives p D fun x D' => P x D' ∧ P' x D' := by
  induction p generalizing D with
  | ret x => exact ⟨a, b⟩
  | draw l k ih => exact fun y => ih y (a y) (b y)
  | ask z k ih => exact fun y => ih y (a y) (b y)

theorem serve {k : (x : Q) → σ → Prog G.Hash (Hash.Ans G) (R x × σ)} {I : Set G.Dg → σ → Prop}
    (e : ∀ x D s, I D s → Gives (k x s) D fun r D' => I D' r.2) (q : Prog Q R α) {s : σ} (i : I D s) :
    Gives (q.serve k s) D fun r D' => I D' r.2 := by
  induction q generalizing D s with
  | ret x => exact i
  | draw l f ih => exact fun b => ih b i
  | ask x f ih => exact bind (e x D s i) fun r D' j => ih r.1 j
end Gives

/-- The names that the oracle has given. -/
def givenNames (T : Tab (Hash.Ans G)) : Set G.Dg := {rid | ∃ x, T (.name x) = some rid}

/-- Under the random oracle the names on a path are answers that the table holds. -/
theorem Gives.law {α : Type} {p : Prog G.Hash (Hash.Ans G) α} {D : Set G.Dg} {P : α → Set G.Dg → Prop} (a : Gives p D P)
    {T : Tab (Hash.Ans G)} (h : D ⊆ givenNames T) : ∀ r ∈ (lawWith G.oracle.answer p T).support, ∃ D' ⊆ givenNames r.2, P r.1 D' := by
  induction p generalizing D T with
  | ret x => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨D, h, a⟩
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (a b) h r hb
  | ask z k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨e, old⟩ := mem_ro (Hash.law G) hy
    refine ih y.1 (a y.1) (fun rid hr => ?_) r hb
    rw [e]
    rcases hr with hr | hr
    · obtain ⟨x, hx⟩ := h hr
      by_cases c : Hash.name x = z
      · subst c; exact ⟨x, by rw [update_self, old _ hx]⟩
      · exact ⟨x, by rw [update_of_ne c, hx]⟩
    · cases z with
      | name x => exact ⟨x, by rw [update_self]; exact congrArg some (Eq.symm hr)⟩
      | _ => exact hr.elim

/-- All names in the state of the functionality lie in `D`. -/
structure NamedIn (D : Set G.Dg) (s : G.Func) : Prop where
  stand : ∀ i n rid, standName s i n = some rid → rid ∈ D
  went : ∀ i n y, s.went i n = some y → y.2 ∈ D
  records : ∀ rid B, s.records rid = some B → rid ∈ D

theorem NamedIn.mono {D D' : Set G.Dg} {s : G.Func} (h : NamedIn D s) (l : D ⊆ D') : NamedIn D' s :=
  ⟨fun i n r e => l (h.stand i n r e), fun i n r e => l (h.went i n r e), fun r B e => l (h.records r B e)⟩

/-- The name that a call reads is among them. -/
theorem NamedIn.reads {D : Set G.Dg} {s : G.Func} (h : NamedIn D s) {c : G.Both} {y : G.Program × G.Dg} (e : readsAt s c = some y) :
    y.2 ∈ D := by
  have one {rid} (e : recorded s rid = some y) : y.2 ∈ D := by
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 e
    exact h.records _ B hB
  have two {i n} (e : (standName s i n).bind (recorded s) = some y) : y.2 ∈ D := by
    obtain ⟨rid, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact one e
  unfold readsAt at e
  split at e <;> first | exact h.went _ _ _ e | exact one e | exact two e | cases e

theorem put_apply {β : Type} (s : G.H → ℕ → β) (i : G.H) (n : ℕ) (b : β) (j : G.H) (m : ℕ) :
    put s i n b j m = if j = i ∧ m = n then b else s j m := by
  unfold put
  by_cases c : j = i
  · subst c
    by_cases d : m = n <;> simp [d]
  · simp [c]

/-- A state whose names are those of an earlier state, and one more name of `D`. -/
theorem NamedIn.step {D : Set G.Dg} {s s' : G.Func} (h : NamedIn D s) {rid : G.Dg} (hr : rid ∈ D) {i : G.H} {n : ℕ}
    (a : s'.stand = s.stand ∨ ∃ b, s'.stand = put s.stand i n b ∧ ∀ r, (b = .joined r ∨ ∃ m, b = .going r m) → r = rid)
    (b : s'.went = s.went ∨ ∃ P, s'.went = put s.went i n (some (P, rid)))
    (c : s'.records = s.records ∨ ∃ B, s'.records = update s.records rid (some B)) : NamedIn D s' := by
  refine ⟨fun j m r e => ?_, fun j m y e => ?_, fun r B e => ?_⟩
  · rcases a with a | ⟨b, a, hb⟩
    · exact h.stand j m r (by simpa only [standName, a] using e)
    · simp only [standName, a, put_apply] at e
      split_ifs at e with q
      · cases b <;> cases e
        exacts [hb _ (.inl rfl) ▸ hr, hb _ (.inr ⟨_, rfl⟩) ▸ hr]
      · exact h.stand j m r e
  · rcases b with b | ⟨P, b⟩
    · exact h.went j m y (b ▸ e)
    · rw [b, put_apply] at e
      split_ifs at e
      · cases e; exact hr
      · exact h.went j m y e
  · rcases c with c | ⟨B', c⟩
    · exact h.records r B (c ▸ e)
    · by_cases q : r = rid
      · exact q ▸ hr
      · rw [c, update_of_ne q] at e
        exact h.records r B e

/-- The name in the answer to a start. -/
def startName : (c : G.Both) → Both.Ans G c → Option G.Dg
  | .inl (.start ..), a => a.map Prod.fst
  | _, _ => none

/-- **Names come from the hash.** Each call keeps the names of the state among those that the hash has given, and the answer to a start
holds such a name. -/
theorem both_gives (c : G.Both) {D : Set G.Dg} {s : G.Func} (h : NamedIn D s) :
    Gives (both X M c s) D fun r D' => NamedIn D' r.2 ∧ ∀ rid, startName c r.1 = some rid → rid ∈ D' := by
  have same {s' : G.Func} (a : s'.stand = s.stand) (b : s'.went = s.went) (c : s'.records = s.records) : NamedIn D s' :=
    ⟨fun i n r e => h.stand i n r (by simpa only [standName, a] using e), b ▸ h.went, c ▸ h.records⟩
  have ended (i n) : NamedIn D { s with stand := put s.stand i n .over } :=
    ⟨fun j m r e => by
      simp only [standName, put_apply] at e
      split_ifs at e
      exact h.stand j m r e, h.went, h.records⟩
  rcases c with c | c
  · cases c with
    | store a l v y => exact ⟨same rfl rfl rfl, nofun⟩
    | give i n y => exact ⟨same rfl rfl rfl, nofun⟩
    | result i n => exact ⟨h, nofun⟩
    | peek i n late => exact ⟨h, nofun⟩
    | draw i =>
      simp only [user]
      split_ifs
      exacts [fun _ => ⟨same rfl rfl rfl, nofun⟩, ⟨h, nofun⟩]
    | start i x priv =>
      simp only [user]
      split
      · exact ⟨h, nofun⟩
      · split_ifs
        · intro rid
          have hr : rid ∈ D ∪ nameIn (.name x) rid := .inr rfl
          have h' := h.mono (D' := D ∪ nameIn (.name x) rid) Set.subset_union_left
          show NamedIn _ (Prod.snd (ite _ _ _)) ∧ ∀ r, startName (.inl (.start i x priv)) (Prod.fst (ite _ _ _)) = some r → _
          split_ifs
          · exact ⟨h'.step hr (.inr ⟨_, rfl, fun r e => by rcases e with e | ⟨_, e⟩ <;> cases e; rfl⟩) (.inl rfl) (.inr ⟨_, rfl⟩),
              fun r e => by cases e; exact hr⟩
          · exact ⟨⟨h'.stand, h'.went, h'.records⟩, nofun⟩
        · exact ⟨h, nofun⟩
  · cases c with
    | hash z => exact fun _ => ⟨h.mono Set.subset_union_left, nofun⟩
    | fix k => exact ⟨same rfl rfl rfl, nofun⟩
    | points => exact ⟨h, nofun⟩
    | «show» rid places => exact ⟨h, nofun⟩
    | go i n =>
      refine ⟨?_, nofun⟩
      dsimp only
      split
      · next rid hs =>
        split
        · split_ifs
          · exact h.step (h.stand i n rid (by simp [standName, hs]))
              (.inr ⟨_, rfl, fun r e => by rcases e with e | ⟨_, e⟩ <;> cases e; rfl⟩) (.inr ⟨_, rfl⟩) (.inl rfl)
          · exact h
        · exact h
      · exact h
    | name rid e =>
      refine ⟨?_, nofun⟩
      dsimp only
      split
      · next B hB =>
        split_ifs
        exacts [⟨h.stand, h.went, fun r B' e => by
          by_cases q : r = rid
          exacts [q ▸ h.records _ _ hB, h.records r B' ((update_of_ne q ..).symm.trans e)]⟩, h]
      · exact h
    | spoil rid =>
      refine ⟨?_, nofun⟩
      split
      · next B hB =>
        split_ifs
        exacts [⟨h.stand, h.went, fun r B' e => by
          by_cases q : r = rid
          exacts [q ▸ h.records _ _ hB, h.records r B' ((update_of_ne q ..).symm.trans e)]⟩, h]
      · exact h
    | enter i n e offset =>
      simp only [adversary]
      split
      · next rid r y hs he =>
        split
        · next B hB =>
          split
          · split_ifs
            · exact fun _ => ⟨h.step (h.records _ _ hB) (.inr ⟨_, rfl, fun r e => by rcases e with e | ⟨_, e⟩ <;> cases e; rfl⟩)
                (.inl rfl) (.inr ⟨_, rfl⟩), nofun⟩
            · exact ⟨h, nofun⟩
          · exact ⟨h, nofun⟩
        · exact ⟨h, nofun⟩
      · exact ⟨h, nofun⟩
    | judge i n o =>
      refine ⟨?_, nofun⟩
      dsimp only
      split
      · split
        · next B hB =>
          split
          · split_ifs
            · exact h.step (h.records _ _ hB) (.inr ⟨_, rfl, fun r e => by rcases e with e | ⟨_, e⟩ <;> cases e⟩)
                (.inl rfl) (.inr ⟨_, rfl⟩)
            · exact ended i n
          · exact ended i n
        · exact ended i n
      exacts [ended i n, ended i n, h]

/-- At the start the functionality holds no name. -/
theorem named_start : ∀ s ∈ (func X M).start.support, NamedIn (givenNames s.2) s.1 := fun s hs => by
  obtain ⟨t, -, ht⟩ := (PMF.mem_support_bind_iff ..).1 hs
  obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht
  exact ⟨nofun, nofun, nofun⟩

/-- **The same under the random oracle.** After each call, each name in the state is the answer to an earlier call for names. -/
theorem named_answer (c : G.Both) (s : (func X M).σ) (h : NamedIn (givenNames s.2) s.1) :
    ∀ r ∈ ((func X M).answer c s).support, NamedIn (givenNames r.2.2) r.2.1 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨D, l, e⟩ := (both_gives (X := X) (M := M) c h).law subset_rfl y hy
  exact e.1.mono l

/-- **After each run from the start,** the name whose streams the next call reads is the answer to an earlier call for names. -/
theorem reads_given {α : Type} (p : Prog G.Both (Both.Ans G) α) : ∀ s ∈ (func X M).start.support,
    ∀ r ∈ (lawWith (func X M).answer p s).support, ∀ c y, readsAt r.2.1 c = some y → ∃ x, r.2.2 (.name x) = some y.2 :=
  fun s hs r hr _ _ e => (lawWith_inv (Inv := fun s : (func X M).σ => NamedIn (givenNames s.2) s.1) named_answer p
    (named_start s hs) r hr).reads e

end SeedEngine.Specified.Proof
