import SeedEngine.Specified.Proof.RealStringsPages
import SeedEngine.Specified.Proof.RealStringsTake
/-! The honest parties of the specification, with uniform salts, are the parties in query form behind the layer for strings. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open Keyed.Proof (IsFix serve_abs_inv)
set_option linter.unusedSectionVars false

/-- A host that reads its state and keeps it. -/
theorem real_serve_still {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} (g : σ → (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α)
    (s : σ) : p.serve (fun x s => (·, s) <$> g s x) s = (·, s) <$> p.via (g s) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, via_bind, via_sample, map_bind, bind_map_left, ih]
  | hc x f ih => simp only [serve_seq, serve_call, via_bind, via_call, map_bind, bind_map_left, ih]

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {X : G.Profile} {I : Intake G} {C : Finset G.Sets}
  {F : S.short.Fn} {α : Type}

variable (S) in
/-- A call of the hash by a party. -/
def realHash (z : Y.Raw) : S.Solving (Y.Ans z) := call (R := Two Y.Ans S.short.Ans) (.inl z)

variable (C F) in
/-- The answer of the keyed function under a label. -/
def realUnder (o : Option S.short.Named) (l : S.short.Label) : S.Solving (S.short.Ans l) :=
  if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l)
  else pure ((o.getD (Classical.arbitrary _)).at F l)

variable (r : S.short.Streams) (τ : Y.Book)

theorem real_hash_via {β : Type} (p : Y.Code β) : (p.via (realHash S)).via (Keyed.answering r) = p :=
  (via_via ..).trans (via_self p)

theorem real_stream (o : Option S.short.Named) (l : S.short.Label) :
    ((realUnder C F o l >>= fun a => (S.lengthen l a).via (realHash S)).via (Keyed.answering r)).via (hopsPaged τ) =
      pure (given C F τ (fun l => S.lengthened τ l (r l)) (o.getD (Classical.arbitrary _)) l) := by
  unfold realUnder given
  split_ifs
  · exact (congrArg (Prog.via (hopsPaged τ)) (real_hash_via r (S.lengthen l (r l)))).trans (real_lengthen_paged τ l _)
  · exact (congrArg (Prog.via (hopsPaged τ)) (real_hash_via r (S.lengthen l _))).trans (real_lengthen_paged τ l _)

theorem real_step {s : G.Real} {o : Option S.short.Named} (hs : Keyed.Proof.Inv X s) (hk : o.isSome = s.known.isSome) (c : G.Call) :
    ((step X I S (realHash S) (fun _ => realUnder C F o) c s).via (Keyed.answering r)).via (hopsPaged τ) =
      ((taking X I c s).via (realRoute S)).via (hopsUp C F τ (fun l => S.lengthened τ l (r l)) o) := by
  have hash (z : G.Hash) : (((Y.expand z).via (realHash S)).via (Keyed.answering r)).via (hopsPaged τ) =
      (realRoute S (.inl z)).via (hopsUp C F τ (fun l => S.lengthened τ l (r l)) o) := by
    rw [real_hash_via]
    exact (via_call (hopsUp C F τ (fun l => S.lengthened τ l (r l)) o) (.inl z)).symm
  rw [step, via_via, via_via, via_via]
  cases o with
  | none =>
    refine real_via_congr (fun q hq => ?_) (taking_unread hs (by simpa using hk.symm) c)
    rcases q with z | y
    · exact (via_via ..).symm.trans (hash z)
    · cases hq
  | some n =>
    refine congrArg (Prog.via · _) (funext fun q => ?_)
    rcases q with z | ⟨j, P, u⟩
    · exact (via_via ..).symm.trans (hash z)
    · refine (via_via ..).symm.trans ?_
      refine (congrArg (Prog.via (hopsPaged τ)) (via_map ..)).trans ((via_map ..).trans ?_)
      exact congrArg (S.read P u <$> ·) (real_stream r τ (some n) (.inl u))

variable (X I S) in
/-- A step of the parties in query form behind the layer for strings, as basic calls. -/
def realGo (c : G.Call) (s : G.Desk × G.Real) : HopsRun S (Call.Ans G c × G.Desk × G.Real) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X I c s.1).serve (realCode S X) s.2).via fun q => call (R := HopsCore.Ans) (.code q)

theorem realGo_serve (g : S.long.Streams) (c : G.Call) (s : G.Desk × G.Real) (o : Option S.short.Named) :
    (realGo S X I c s).serve (hopsAbove C F τ g) o = (fun r => ((r.1.1, r.1.2, r.2), o)) <$>
      (((intake X I c s.1).serve (asks X) s.2).via (realRoute S)).via (hopsUp C F τ g o) := by
  have one (q : HopsQuery G) (o : Option S.short.Named) :
      (call (R := HopsCore.Ans) (.code q)).serve (hopsAbove C F τ g) o = (·, o) <$> hopsUp C F τ g o q := serve_call ..
  rw [realGo, serve_map, serve_via, via_serve]
  simp only [one]
  rw [real_serve_still fun o q => hopsUp C F τ g o q, Functor.map_map]
  rfl

theorem realGo_taking (g : S.long.Streams) {c : G.Call} {s : G.Desk × G.Real} {o : Option S.short.Named}
    (h : RealHolds X o.isSome s.1 s.2) :
    (fun r => (r.1.1, r.1.2.2, r.2)) <$> (realGo S X I c s).serve (hopsAbove C F τ g) o =
      (fun x => (x.1, x.2, o)) <$> ((taking X I c s.2).via (realRoute S)).via (hopsUp C F τ g o) := by
  rw [realGo_serve, ← intake_taking h.1, via_map, via_map, Functor.map_map, Functor.map_map]

theorem realGo_holds (g : S.long.Streams) {c : G.Call} (hc : ¬ IsFix c) {s : G.Desk × G.Real} {o : Option S.short.Named}
    (h : RealHolds X o.isSome s.1 s.2) :
    Common.Leaves (fun r => RealHolds X r.2.isSome r.1.2.1 r.1.2.2) ((realGo S X I c s).serve (hopsAbove C F τ g) o) := by
  rw [realGo_serve]
  exact Keyed.Proof.Ends.map' (Keyed.Proof.Ends.via (Keyed.Proof.Ends.via (h.intake hc) _) _) fun _ => id

theorem front_run {c : G.Call} (hc : ¬ IsFix c) (hd : ∀ i, c ≠ .draw i) (hh : ∀ z, c ≠ .hash z) (s : G.Desk × G.Real) :
    hopsFront X I (realCode S X) realMark realStage (.run c) s = realGo S X I c s := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc | exact absurd rfl (hd _) | exact absurd rfl (hh _)

theorem unsalted_run {c : G.Call} (hc : ¬ IsFix c) (hd : ∀ i, c ≠ .draw i) (s : G.Real × Option S.short.Named) :
    realUnsalted X I C F (.run c) s =
      (fun o => (o.1, o.2, s.2)) <$> step X I S (realHash S) (fun _ => realUnder C F s.2) c s.1 := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc | exact absurd rfl (hd _)

theorem unsalted_draw (i : G.H) (z : Y.Beside) (s : G.Real × Option S.short.Named) :
    realUnsalted X I C F (.draw i z) s =
      (fun o => (o.1, o.2, s.2)) <$> step X I S (realHash S) (fun _ => realUnder C F s.2) (.draw i) s.1 := by
  simp only [realUnsalted, step, taking, asks, engine, hashOnly]
  split_ifs <;> rfl

theorem real_call (c : S.Act) (u : (G.Desk × G.Real) × Option S.short.Named) (h : RealHolds X u.2.isSome u.1.1 u.1.2) :
    (fun r => (r.1.1, r.1.2.2, r.2)) <$> (hopsFront X I (realCode S X) realMark realStage c u.1).serve
        (hopsAbove C F τ fun l => S.lengthened τ l (r l)) u.2 =
      ((realUnsalted X I C F c (u.1.2, u.2)).via (Keyed.answering r)).via (hopsPaged τ) ∧
    Common.Leaves (fun r => RealHolds X r.2.isSome r.1.2.1 r.1.2.2)
      ((hopsFront X I (realCode S X) realMark realStage c u.1).serve (hopsAbove C F τ fun l => S.lengthened τ l (r l)) u.2) := by
  obtain ⟨s, o⟩ := u
  rcases c with c | ⟨i, z⟩ | n | ⟨a, x⟩ | z | ⟨i, n, u⟩
  · by_cases hc : IsFix c
    · obtain ⟨t, rfl⟩ := hc; exact ⟨rfl, h⟩
    by_cases hd : ∃ i, c = .draw i
    · obtain ⟨i, rfl⟩ := hd; exact ⟨rfl, h⟩
    have hd' (i) : c ≠ .draw i := fun e => hd ⟨i, e⟩
    rw [unsalted_run hc hd', via_map, via_map, real_step r τ h.2.1 h.2.2]
    by_cases hh : ∃ z, c = .hash z
    · obtain ⟨z, rfl⟩ := hh
      have e : (hopsFront X I (realCode S X) realMark realStage (.run (.hash z)) s).serve (hopsAbove C F τ fun l => S.lengthened τ l (r l)) o =
          (fun a => ((a, s), o)) <$> (Y.expand z).via (hopsPaged τ) := by
        simp only [hopsFront, serve_map, serve_call, hopsAbove, Functor.map_map]
      have e' : ((taking X I (.hash z) s.2).via (realRoute S)).via (hopsUp C F τ (fun l => S.lengthened τ l (r l)) o) =
          (·, s.2) <$> (Y.expand z).via (hopsPaged τ) := rfl
      rw [e, e', Functor.map_map, Functor.map_map]
      exact ⟨rfl, Keyed.Proof.Ends.map _ fun _ => h⟩
    · rw [front_run hc hd' fun z e => hh ⟨z, e⟩]
      exact ⟨realGo_taking τ _ h, realGo_holds τ _ hc h⟩
  · rw [unsalted_draw, via_map, via_map, real_step r τ h.2.1 h.2.2]
    exact ⟨realGo_taking τ _ h, realGo_holds τ _ (c := .draw i) (fun ⟨_, a⟩ => nomatch a) h⟩
  · exact ⟨rfl, ⟨h.1.1, h.1.2, h.1.3⟩, h.2.1.dressed s.2.hid (k := some fun _ => s.2.hid) fun _ => rfl, rfl⟩
  · refine ⟨Eq.symm ?_, h⟩
    refine (congrArg (Prog.via (hopsPaged τ)) (via_map ..)).trans ((via_map ..).trans ?_)
    exact congrArg ((·, s.2, o) <$> ·) (real_stream r τ o (.inr (a, x)))
  · have e : (hopsFront X I (realCode S X) realMark realStage (.hash z) s).serve (hopsAbove C F τ fun l => S.lengthened τ l (r l)) o =
        (fun a => ((a, s), o)) <$> hopsPaged τ z := by
      simp only [hopsFront, serve_map, serve_call, hopsAbove, Functor.map_map]
    rw [e, Functor.map_map]
    exact ⟨rfl, Keyed.Proof.Ends.map _ fun _ => h⟩
  · have e := clocked_serve (S := S) (o := realStage s.2 i n) (i := i)
      (serve_call (hopsAbove C F τ fun l => S.lengthened τ l (r l)) (.code (.inr u)) o)
    simp only [hopsFront, serve_map, e, Functor.map_map]
    refine ⟨?_, Keyed.Proof.Ends.map _ fun _ => h⟩
    simp only [realUnsalted, opened, via_map, clocked_via]
    refine congrArg _ (clocked_congr fun t a _ => ?_)
    obtain ⟨L, b, -⟩ := realStage_some a
    obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.1 (h.2.2.trans (h.2.1.runs i n L b).2.1)
    exact (real_stream r τ (some k) (.inl u)).symm

theorem real_run (A : S.Holder α) :
    ((Prod.fst <$> A.serve (realUnsalted X I C F) (.first (Classical.arbitrary _), none)).via (Keyed.answering r)).via (hopsPaged τ) =
      Prod.fst <$> (hopsOuter X I (realCode S X) realMark realStage (.first (Classical.arbitrary _)) A).serve
        (hopsAbove C F τ fun l => S.lengthened τ l (r l)) none := by
  have key := serve_abs_inv (fun u : (G.Desk × G.Real) × Option S.short.Named => (u.1.2, u.2))
    (I := fun u => RealHolds X u.2.isSome u.1.1 u.1.2)
    (h := fun c u => (fun r => (r.1.1, r.1.2, r.2)) <$> (hopsFront X I (realCode S X) realMark realStage c u.1).serve
      (hopsAbove C F τ fun l => S.lengthened τ l (r l)) u.2)
    (h' := fun c s => ((realUnsalted X I C F c s).via (Keyed.answering r)).via (hopsPaged τ))
    (fun c u hu => by rw [Functor.map_map]; exact (real_call r τ c u hu).1)
    (fun c u hu => Keyed.Proof.Ends.map' (real_call r τ c u hu).2 fun _ => id) A
    (s := ((⟨0, fun _ _ => none⟩, .first (Classical.arbitrary _)), none)) ⟨⟨rfl, nofun, nofun⟩, Keyed.Proof.Inv.first _, rfl⟩
  rw [via_map, via_map, via_serve, via_serve, ← key, hopsOuter, serve_map, serve_serve_pair]
  simp only [Functor.map_map]

theorem realStrings : RealStrings := by
  intro G _ Y S X I C F α A
  unfold realUnsaltedWorld hopsShortWorld hopsAboveOn
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun r => ?_)
  simp only [← real_run]
  exact real_paged _

end SeedEngine.Specified.Proof
