import SeedEngine.Specified.Proof.IdealQuery
/-! Both ideal worlds are worlds of the ideal code in query form. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common Finset Function Classical Setting Streaming
open SeedEngine.Keyed.Proof (IsFix serve_abs_inv Ends.congr Ends.map Ends.map' Ends.seq Ends.pure Ends.mono Ends.bind Ends.via
  Ends.triv)
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {Y : Hashing G} {S : Streaming Y} {α : Type}

theorem inv_first (t : G.Dg → G.Stream) : IdealInv X ∅ (idealFirst t) :=
  ⟨fun _ _ _ h => (by rcases h with h | h <;> cases h), nofun, nofun, nofun⟩

theorem func_law (p : Prog G.Both (Both.Ans G) α) : (func X M).law p =
    (unif (G.Dg → G.Stream)).bind fun t => G.oracle.law (Prod.fst <$> p.serve (both X M) (idealFirst t).2) := by
  simp only [Env.law_serve]
  simp only [Env.law, Env.served, func, PMF.bind_bind, PMF.bind_map]
  rfl

theorem joint_fix (T : G.Program → G.Table) (s : G.Sim × G.Func) : joint X M (.fix T) s =
    pure ((), retable s.1 (some (s.1.known.getD T)), knowing s.2 (some (s.2.known.getD fun P => (T P).src))) := rfl

/-- The call that names streams, read through the tables of the named keys. -/
theorem settle_fix {N : Type} (ρ : Option N → Raws S) {o : Option N} {s : G.Sim × G.Func} (h : Marked o.isSome s) (n : N) :
    joint X M (.fix (tablesOf (ρ (some n)))) (settle (ρ o) s) = pure ((), settle (ρ (some (o.getD n))) (idealMark s)) := by
  rw [joint_fix]
  obtain ⟨⟨k, _⟩, ⟨_, k', _⟩⟩ := s
  cases o <;> cases k <;> cases k' <;> first | rfl | exact Bool.noConfusion h.1 | exact Bool.noConfusion h.2

theorem marked_mark (s : G.Sim × G.Func) : Marked true (idealMark s) := ⟨rfl, rfl⟩

variable (C : Finset G.Sets)

/-! ## The plain world -/

theorem hopsDown_eq (g : S.long.Streams) (o : Option S.long.Named) : hopsDown C g o = answer call (lowRaws C g o) :=
  funext fun q => by cases q <;> rfl

theorem hopsLow_run {σ : Type} (k : HopsCode S σ) (fx : σ → σ) (g : S.long.Streams) {c : G.Call} (hc : ¬ IsFix c)
    (u : σ × Option S.long.Named) :
    hopsLow C k fx g (.run c) u = (fun o => (o.1, o.2, u.2)) <$> (k c u.1).via (hopsDown C g u.2) := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc

theorem ideal_law (p : Prog G.Call (Call.Ans G) α) : (Setting.ideal X M).law p =
    (unif (G.Dg → G.Stream)).bind fun t => G.oracle.law (Prod.fst <$> p.serve (joint X M) (idealFirst t)) := by
  rw [Setting.ideal, ← Env.law_serve, func_law]
  refine congrArg _ (funext fun t => congrArg G.oracle.law ?_)
  rw [serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  rfl

theorem settle_stage (ρ : Raws S) (s : G.Sim × G.Func) : idealStage (settle ρ s) = idealStage s := by
  unfold settle
  split <;> rfl

theorem low_eq (g : S.long.Streams) (t : G.Dg → G.Stream) (B : ClockHolder S α) :
    Prod.fst <$> (clockDressed C g B).serve (looking (joint X M) idealStage) (idealFirst t) =
      Prod.fst <$> B.serve (hopsTimed C (idealCode X M S) idealMark idealStage g) (idealFirst t, none) := by
  have e := serve_abs_inv (fun u : (G.Sim × G.Func) × Option S.long.Named => (u.2, settle (lowRaws C g u.2) u.1))
    (I := fun u => Marked u.2.isSome u.1) (h := hopsTimed C (idealCode X M S) idealMark idealStage g)
    (h' := fun c v => (fun r => (r.1.1, r.1.2, r.2)) <$> (clockDress C g c v.1).serve (looking (joint X M) idealStage) v.2)
    (fun c u i => ?_) (fun c u i => ?_) B (s := (idealFirst t, none)) ⟨rfl, rfl⟩
  · rw [clockDressed, serve_map, serve_serve_pair]
    have e' := congrArg (Prod.fst <$> ·) e
    simp only [Functor.map_map] at e' ⊢
    exact e'.symm
  · rcases c with (c | n | ⟨a, x⟩) | ⟨j, n, v⟩
    · by_cases hc : IsFix c
      · obtain ⟨k, rfl⟩ := hc
        rfl
      · have e : dress C (Classical.arbitrary _) g (.run c) = call c := by cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc
        have s := (code_step (X := X) (M := M) call (lowRaws C g u.2) hc u.1).trans (via_self _)
        simp only [hopsTimed, clockDress, e, via_call, serve_map, serve_call, looking, Functor.map_map, hopsLow_run C _ _ g hc,
          hopsDown_eq, ← s]
    · have s := settle_fix (X := X) (M := M) (lowRaws C g) i n
      simp only [hopsTimed, hopsLow, clockDress, dress, via_call, serve_map, serve_call, looking]
      erw [s]
      rfl
    · rfl
    · obtain ⟨w, e⟩ := clocked_pure (S := S) (idealStage u.1 j n) j v (lowRaws C g u.2 v)
      simp only [hopsTimed, clockDress, serve_seq, serve_call, looking, pure_bind, settle_stage, hopsDown_eq, answer, e]
      rfl
  · rcases c with (c | n | ⟨a, x⟩) | ⟨j, n, v⟩
    · by_cases hc : IsFix c
      · obtain ⟨k, rfl⟩ := hc
        exact i
      · simp only [hopsTimed]
        rw [hopsLow_run C _ _ g hc]
        exact Ends.map' (Ends.via (code_marked hc i) _) fun _ e => e
    · exact marked_mark _
    · exact i
    · exact Ends.map _ fun _ => i

/-! ## The world over the calls of the specification -/
section General
variable {Q Q' Z σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- A host that hands further calls on. -/
def beside (h : (c : Q) → σ → Prog Q' R' (R c × σ)) : (c : Q ⊕ Z) → σ → Prog (Q' ⊕ Z) (Two R' V) (Two R V c × σ)
  | .inl c, f => (h c f).via fun z => call (R := Two R' V) (.inl z)
  | .inr r, f => (·, f) <$> call (R := Two R' V) (.inr r)

theorem keeps_swap (ν : (z : Z) → PMF (V z)) (h : (c : Q) → σ → Prog Q' R' (R c × σ)) (B : Prog (Q ⊕ Z) (Two R V) α) (T) (f : σ) :
    (fun r => r.1.1) <$> (B.serve (keeps ν) T).serve h f = (fun r => r.1.1) <$> (B.serve (beside h) f).serve (keeps ν) T := by
  induction B using Prog.induction_do generalizing T f with
  | hp a => rfl
  | hs _ p k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc c k ih =>
    rcases c with c | r
    · simp only [serve_seq, serve_call, keeps, beside, serve_via, serve_still, via_self, bind_map_left, map_bind, ih]
    · cases e : T r <;>
        simp only [serve_seq, serve_call, keeps, beside, e, bind_map_left, map_bind, ih, serve_sample, pure_bind]
end General

variable (Y) in
/-- Names go to the oracle of the functionality, and all other calls to an oracle beside it. -/
def apartNames : (z : Y.Raw) → Prog (G.Hash ⊕ Y.Other) (Two (Hash.Ans G) Hashing.Other.Ans) (Y.Ans z)
  | .inl x => call (R := Two (Hash.Ans G) Hashing.Other.Ans) (.inl (.name x))
  | .inr z => call (R := Two (Hash.Ans G) Hashing.Other.Ans) (.inr z)

/-- The two tables as one. -/
def oneTable (u : Tab (Hashing.Other.Ans (Y := Y)) × Tab (Hash.Ans G)) : Tab Y.Ans
  | .inl x => u.2 (.name x)
  | .inr z => u.1 z

theorem apart_law (p : Y.Code α) : G.oracle.law (aside (fun z : Y.Other => unif z.Ans) (p.via (apartNames Y))) = Y.oracle.law p := by
  have e := lawWith_abs (h := under (ro (Hash.law G)) fun z T => (apartNames Y z).serve (keeps fun z : Y.Other => unif z.Ans) T)
    oneTable (h' := ro Y.law) (fun z u => ?_) p (fun _ => none, fun _ => none)
  · rw [aside, serve_via, Env.law_serve]
    refine (PMF.bind_map ..).trans ((PMF.pure_bind ..).trans (Eq.trans ?_ (PMF.pure_bind ..).symm))
    have e' := congrArg (PMF.map Prod.fst) e
    rw [PMF.map_comp] at e'
    refine e'.trans (congrArg (fun T => (lawWith (ro Y.law) p T).map Prod.fst) (funext fun z => by cases z <;> rfl))
  · obtain ⟨T', T⟩ := u
    rcases z with x | z
    · simp only [under, apartNames, serve_call, keeps, lawWith_map, lawWith_call, PMF.map_comp]
      cases e : T (.name x) with
      | some v =>
        refine Eq.trans ?_ (ro_some Y.law (T := oneTable (T', T)) (z := .inl x) e).symm
        rw [ro_some _ e, PMF.pure_map]
        rfl
      | none =>
        refine Eq.trans ?_ (ro_none Y.law (T := oneTable (T', T)) (z := .inl x) e).symm
        rw [ro_none _ e, PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun v => congrArg (Prod.mk v) (funext fun y => ?_))
        rcases y with y | y
        · by_cases c : y = x
          · subst c; simp [oneTable]
          · simp [oneTable, c]
        · simp [oneTable]
    · simp only [under, apartNames, serve_call, keeps]
      cases e : T' z with
      | some v =>
        refine Eq.trans ?_ (ro_some Y.law (T := oneTable (T', T)) (z := .inr z) e).symm
        rw [lawWith_pure, PMF.pure_map, PMF.pure_map]
      | none =>
        refine Eq.trans ?_ (ro_none Y.law (T := oneTable (T', T)) (z := .inr z) e).symm
        rw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp, PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun v => congrArg (Prod.mk v) (funext fun y => ?_))
        rcases y with y | y
        · simp [oneTable]
        · by_cases c : y = z
          · subst c; simp [oneTable]
          · simp [oneTable, c]

variable (τ : Y.Book)

/-- A call of the hash as the specification makes it, over the two oracles. -/
def spread (z : G.Hash) : Prog (G.Hash ⊕ Y.Other) (Two (Hash.Ans G) Hashing.Other.Ans) (Hash.Ans G z) :=
  ((Y.expand z).via (hopsPaged τ)).via (apartNames Y)

theorem onward_serve (z : Y.Raw) (f : G.Func) :
    (onward τ z).serve (beside (both X M)) f = (·, f) <$> (hopsPaged τ z).via (apartNames Y) := by
  rcases z with x | z
  · rfl
  · cases z <;> rfl

theorem names_spread {β : Type} {p : Prog G.Hash (Hash.Ans G) β} (h : p.Calls (fun | .name _ => false | _ => true) 0) :
    (p.via fun z => call (R := Two (Hash.Ans G) Hashing.Other.Ans) (.inl z)) = p.via (spread τ) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs _ p k ih => simp only [via_bind, via_sample]; exact congrArg _ (funext fun b => ih b (h b))
  | hc z k ih =>
    have e : spread τ z = call (R := Two (Hash.Ans G) Hashing.Other.Ans) (.inl z) := by
      have := h.1
      cases z <;> first | rfl | exact absurd this (show ¬ 1 ≤ 0 by decide)
    simp only [via_bind, via_call, e]
    exact congrArg _ (funext fun b => ih b ((h.2 b).mono (Nat.zero_sub _).le))

/-- Calls of the hash go as the specification makes them, and all other calls go to the functionality. -/
def turn : (c : G.Both) → Acting Y (Both.Ans G c)
  | .inr (.hash z) => (Y.expand z).via (onward τ)
  | c => call (R := Two (Both.Ans G) Hashing.Other.Ans) (.inl c)

theorem turn_serve (x : G.Both) (f : G.Func) : (turn τ x).serve (beside (both X M)) f = (both X M x f).via (spread τ) := by
  have rest (x : G.Both) (h : overBoth (fun | .name _ => false | _ => true) false x = false) :
      (call (R := Two (Both.Ans G) Hashing.Other.Ans) (.inl x)).serve (beside (both X M)) f = (both X M x f).via (spread τ) := by
    have c := both_calls (X := X) (M := M) (o := fun | .name _ => false | _ => true) (b := false) (fun _ => rfl) x f
    rw [h] at c
    rw [serve_call, ← names_spread τ c]
    rfl
  rcases x with x | x
  · exact rest _ (by cases x <;> rfl)
  · cases x with
    | hash z => simp only [turn, serve_via, onward_serve, serve_still, adversary, via_map, via_call, spread, via_via]
    | _ => exact rest _ rfl

variable (I : Intake G)

theorem inward_serve (c : G.Call) (s : G.Desk × G.Sim) (f : G.Func) : (inward X I M τ c s).serve (beside (both X M)) f =
    (fun r => ((r.1.1, r.1.2, r.2.1), r.2.2)) <$> ((intake X I c s.1).serve (joint X M) (s.2, f)).via (spread τ) := by
  have e : inward X I M τ c s = (fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X I c s.1).serve (front X M) s.2).via (turn τ) := rfl
  rw [e, serve_map, serve_via]
  simp only [turn_serve]
  rw [← via_serve, serve_serve_pair, via_map, Functor.map_map]
  rfl

theorem intake_fixless {c : G.Call} (hc : ¬ IsFix c) (d : G.Desk) : (intake X I c d).Calls (fun c => IsFix c) 0 := by
  have one {x : G.Call} (h : ¬ IsFix x) : (call x : Prog G.Call (Call.Ans G) _).Calls (fun c => IsFix c) 0 :=
    .call_zero (by exact decide_eq_false h) 0
  cases c with
  | reply i n e entry =>
    refine none_then ?_ fun _ => .map (one (by rintro ⟨_, ⟨⟩⟩))
    generalize ((d.runs i n).elim [] fun y => I.split y.1 i y.2.1 e) = l
    induction l with
    | nil => trivial
    | cons y l ih => exact none_then (one (by rintro ⟨_, ⟨⟩⟩)) fun _ => ih
  | _ => exact .map (one hc)

theorem intake_marked {c : G.Call} (hc : ¬ IsFix c) (d : G.Desk) {b : Bool} {s : G.Sim × G.Func} (h : Marked b s) :
    Common.Leaves (fun r => Marked b r.2) ((intake X I c d).serve (idealCode X M S) s) :=
  leaves_serve_on (ok := fun c => ¬ IsFix c) (fun _ _ a i => code_marked a i) ((intake_fixless I hc d).of_le fun c => by simp) h

variable (F : S.short.Fn) (g : S.long.Streams)

/-- The streams that reads give in this world. -/
def highRaws (o : Option S.short.Named) : Raws S := fun u =>
  o.elim (Classical.arbitrary (S.long.Raw u)) fun n => given C F τ g n (.inl u)

theorem hopsUp_eq (o : Option S.short.Named) :
    hopsUp C F τ g o = answer (fun z => (Y.expand z).via (hopsPaged τ)) (highRaws C τ F g o) := funext fun q => by cases q <;> rfl

/-- The states of the specified simulator and of the functionality. -/
def highState (u : G.Desk × (G.Sim × G.Func) × Option S.short.Named) : ((G.Desk × G.Sim) × Option S.short.Named) × G.Func :=
  (((u.1, (settle (highRaws C τ F g u.2.2) u.2.1).1), u.2.2), (settle (highRaws C τ F g u.2.2) u.2.1).2)

theorem high_go {c : G.Call} (hc : ¬ IsFix c) (u : G.Desk × (G.Sim × G.Func) × Option S.short.Named) :
    (fun r => (r.1, highState C τ F g r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2, u.2.2)) <$>
        ((intake X I c u.1).serve (idealCode X M S) u.2.1).via (hopsUp C F τ g u.2.2)).via (apartNames Y) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun o => (o.1, o.2, (highState C τ F g u).1.2)) <$>
        inward X I M τ c (highState C τ F g u).1.1).serve (beside (both X M)) (highState C τ F g u).2 := by
  have e := congrArg (Prog.via (apartNames Y)) (code_serve (X := X) (M := M) (fun z => (Y.expand z).via (hopsPaged τ))
    (highRaws C τ F g u.2.2) (intake_fixless (X := X) I hc u.1) u.2.1)
  rw [via_via _ (apartNames Y), via_map] at e
  rw [serve_map, inward_serve, hopsUp_eq]
  erw [← e]
  simp only [via_map, Functor.map_map]
  rfl

theorem high_eq (A : S.Holder α) : ideal X I C F M A =
    (unif (G.Dg → G.Stream)).bind fun t => hopsHighWorld X I C F (idealCode X M S) idealMark idealStage (idealFirst t) A := by
  simp only [ideal, hopsHighWorld, func_law]
  rw [PMF.bind_comm (unif (G.Dg → G.Stream))]
  refine congrArg _ (funext fun τ => ?_)
  rw [PMF.bind_comm (unif (G.Dg → G.Stream))]
  refine congrArg _ (funext fun g => congrArg _ (funext fun t => ?_))
  rw [← apart_law]
  refine congrArg G.oracle.law ?_
  have e := serve_abs_inv (highState C τ F g) (I := fun u => Marked u.2.2.isSome u.2.1)
    (h := fun c u => (hopsHigh X I C F (idealCode X M S) idealMark idealStage τ g c u).via (apartNames Y))
    (h' := fun c u => (fun r => (r.1.1, r.1.2, r.2)) <$> (simulator X I C F M τ g c u.1).serve (beside (both X M)) u.2)
    (fun c u i => ?_) (fun c u i => Ends.via ?_ _) A (s := (⟨0, fun _ _ => none⟩, idealFirst t, none)) ⟨rfl, rfl⟩
  · have e' := congrArg (Prod.fst <$> ·) e
    simp only [Functor.map_map] at e'
    rw [simulated, aside, serve_map, Functor.map_map, keeps_swap, serve_map, serve_serve_pair, Functor.map_map, aside, via_map, via_serve,
      e', serve_map, serve_map, Functor.map_map, Functor.map_map]
    rfl
  · rcases c with c | ⟨j, z⟩ | n | ⟨a, x⟩ | z | ⟨j, n, v⟩
    · cases c with
      | fix k => rfl
      | draw j => rfl
      | _ => exact high_go C τ I F g (by rintro ⟨_, ⟨⟩⟩) u
    · exact high_go C τ I F g (c := .draw j) (by rintro ⟨_, ⟨⟩⟩) u
    · have e := settle_fix (X := X) (M := M) (highRaws C τ F g) i n
      have e' := inward_serve (X := X) (M := M) τ I (.fix (tablesOf (highRaws C τ F g (some n)))) (highState C τ F g u).1.1
        (highState C τ F g u).2
      simp only [intake, desk, serve_map, serve_call] at e'
      refine Eq.symm ((congrArg _ ((serve_map ..).trans (congrArg _ e'))).trans ?_)
      erw [e]
      rfl
    · rfl
    · simp only [hopsHigh, simulator, serve_map, onward_serve, via_map, Functor.map_map]
    · obtain ⟨w, e⟩ := clocked_pure (S := S) (idealStage u.2.1 j n) j v (highRaws C τ F g u.2.2 v)
      have s : simStage (highState C τ F g u).1.1.2 = idealStage u.2.1 := settle_stage ..
      have a : hopsHigh X I C F (idealCode X M S) idealMark idealStage τ g (.clock j n v) u = pure (w, u) :=
        congrArg ((·, u) <$> ·) (e ..)
      have b : simulator X I C F M τ g (.clock j n v) (highState C τ F g u).1 = pure (w, (highState C τ F g u).1) := by
        simp only [simulator, s]
        exact congrArg (_ <$> ·) (e ..)
      rw [a, b]
      rfl
  · have go {c : G.Call} (hc : ¬ IsFix c) : Common.Leaves (fun r : Call.Ans G c × _ => Marked r.2.2.2.isSome r.2.2.1)
        ((fun r => (r.1.1, r.1.2, r.2, u.2.2)) <$> ((intake X I c u.1).serve (idealCode X M S) u.2.1).via (hopsUp C F τ g u.2.2)) :=
      Ends.map' (Ends.via (intake_marked I hc u.1 i) _) fun _ e => e
    rcases c with c | ⟨j, z⟩ | n | ⟨a, x⟩ | z | ⟨j, n, v⟩
    · by_cases hc : IsFix c
      · obtain ⟨k, rfl⟩ := hc
        exact i
      · have := go hc
        cases c <;> first | exact this | exact i
    · exact go (c := .draw j) (by rintro ⟨_, ⟨⟩⟩)
    · exact marked_mark _
    · exact i
    · exact Ends.map _ fun _ => i
    · exact Ends.map _ fun _ => i

end SeedEngine.Specified.Proof
