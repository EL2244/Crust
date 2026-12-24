import SeedEngine.Specified.Proof.JoinCode
/-! Both worlds on fixed tables, call by call. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Join
open Finset Classical Common Streaming
open Function hiding eval
open SeedEngine.Setting (Has hiddenKeys)
open Setup.Setting (Serves Gate Look Draw fromRun naming front hiddenSets)
open Setup.Proof (under_keeps_inl under_keeps_inr)
open Setup.Proof.Stored
open Setup.Proof.Feed (beside via_beside value fromRun_still still_map Reader looked Admits admitted readM ByName)
open Keyed (answering)
open scoped ENNReal

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) (F : P.Dg → S.short.Fn) (F₀ : S.short.Fn) {B α : Type} {RB : B → Type}
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (C : Finset E.Sets)

variable (Y) in
/-- The state below the gate in the first world. -/
abbrev Below := E.Real × Tab Y.Ans × Z.σ × P.Func

/-- The honest parties on stored keys. -/
def onRuns : (c : (B ⊕ P.Look) ⊕ Down S P) → E.Real →
    Prog ((B ⊕ P.Look) ⊕ Y.Raw) (Two (Two RB Look.Ans) Y.Ans) (Two (Two RB Look.Ans) Down.Ans c × E.Real)
  | .inl c, s => .ask (.inl c) fun a => .ret (a, s)
  | .inr c, s => parties X I (R := Two (Two RB Look.Ans) Y.Ans) (fun z => .ask (.inr z) .ret)
      (fromRun T F fun c => .ask (.inl (.inr c)) .ret) c s
theorem above_eq (A : Joint S P B RB α) :
    above T X I F A = aside Y.law (Prod.fst <$> (gated T A).serve (onRuns T X I F) (.first (Classical.arbitrary _))) := rfl

/-- The ideal world of the set-up, with calls that name keys to the engine. -/
def onNames : (c : (B ⊕ P.Look) ⊕ Down S P) → Z.σ × P.Func →
    Prog (S.Act ⊕ P.Draw) (Two Act.Ans (Draw.Ans P)) (Two (Two RB Look.Ans) Down.Ans c × Z.σ × P.Func)
  | .inl c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> ((front opens Z c s.1).serve Setup.Setting.step s.2).via fun w => .ask (.inr w) .ret
  | .inr (.fix n), s => .ask (.inr (.inl n)) fun hid =>
      .ask (.inl (.fix (naming T F n ((s.2.named n).getD (Classical.arbitrary _)) hid))) fun _ => .ret ((), s)
  | .inr (.run c _), s => .ask (.inl (.run c)) fun a => .ret (a, s)
  | .inr (.draw i z), s => .ask (.inl (.draw i z)) fun a => .ret (a, s)
  | .inr (.stream _ _ a x), s => .ask (.inl (.read a x)) fun a => .ret (a, s)
  | .inr (.hash z), s => .ask (.inl (.hash z)) fun a => .ret (a, s)
  | .inr (.clock i n u _), s => .ask (.inl (.clock i n u)) fun a => .ret (a, s)
theorem beneath_eq (A : Joint S P B RB α) : beneath T F opens Z A =
    sample Z.first >>= fun z => aside (Draw.law P) (Prod.fst <$> (gated T A).serve (onNames T F opens Z) (z, blank P)) := rfl

/-- A read under a hidden key of a set is a call. Other reads go to the ideal step in the state `s`. -/
def openRead (s : P.Func) (j : E.H) (m : P.Id) (l : S.short.Label) : Prog ((Y.Raw ⊕ P.Dg × S.short.Label) ⊕ P.Draw)
    (Two (Two Y.Ans fun z : P.Dg × S.short.Label => S.short.Ans z.2) (Draw.Ans P)) (S.short.Ans l) :=
  if S.short.keyOf l ∈ hiddenSets C then .ask (.inl (.inr ((s.name m).getD (Classical.arbitrary _), l))) .ret
  else fromRun T F (fun c => (Prod.fst <$> Setup.Setting.step (.inl (.look c)) s).via fun w => .ask (.inr w) .ret) j m l
/-- The ideal world of the set-up and the honest parties of the engine. -/
def onBoth : (c : (B ⊕ P.Look) ⊕ Down S P) → (Z.σ × P.Func) × E.Real → Prog ((Y.Raw ⊕ P.Dg × S.short.Label) ⊕ P.Draw)
    (Two (Two Y.Ans fun z : P.Dg × S.short.Label => S.short.Ans z.2) (Draw.Ans P))
    (Two (Two RB Look.Ans) Down.Ans c × (Z.σ × P.Func) × E.Real)
  | .inl c, s => (fun r => (r.1.1, (r.1.2, r.2), s.2)) <$>
      ((front opens Z c s.1.1).serve Setup.Setting.step s.1.2).via fun w => .ask (.inr w) .ret
  | .inr c, s => (fun r => (r.1, s.1, r.2)) <$> parties X I (fun z => .ask (.inl (.inl z)) .ret) (openRead T F C s.1.2) c s.2
theorem revealed_eq (A : Joint S P B RB α) : revealed T X I F opens Z C A = sample Z.first >>= fun z =>
    aside (Draw.law P) (Prod.fst <$> (gated T A).serve (onBoth T X I F opens Z C) ((z, blank P), .first (Classical.arbitrary _))) := rfl

/-- The answers to requests, from the runs that a call names. -/
def readL (rd : E.H → P.Id → S.short.Streams) (c : Down S P) (y : E.H × S.short.Label) : S.short.Ans y.2 :=
  (whose c y.1).elim (Classical.arbitrary _) fun m => rd y.1 m y.2

/-- The answers to requests on named keys. -/
def readR (g : S.short.Streams) (k : S.short.Named) (y : E.H × S.short.Label) : S.short.Ans y.2 := Setup.Proof.Feed.given F₀ C g k y.2

/-- Below the gate, the engine on what parties read from their runs. -/
def midL (rd : Reader E S.short P) (u : Draws P) : (c : (B ⊕ P.Look) ⊕ Down S P) → Below Y Z →
    PMF (Two (Two RB Look.Ans) Down.Ans c × Below Y Z)
  | .inl c, x => (low opens Z u c x.2.2).map fun r => (r.1, x.1, x.2.1, r.2)
  | .inr c, x => (lawWith (beside Y.law (readL (rd x.2.2.2) c)) (code X I c x.1) x.2.1).map fun r => (r.1.1, r.1.2, r.2, x.2.2)

/-- The engine on named keys and the answers `g`. -/
def keyedOn (g : S.short.Streams) := under (fun x t => lawWith (ro Y.law) (answering g x) t) (opened X I C F₀)
/-- Below the gate, the ideal step beside this engine. -/
def midR (u : Draws P) (g : S.short.Streams) := under (fun x t => lawWith (keyedOn X I F₀ C g) (answering u x) t) (onNames T F opens Z)
/-- The state of the second world. -/
def emb (o : Option S.short.Named) (x : Below Y Z) : (Z.σ × P.Func) × (E.Real × Option S.short.Named) × Tab Y.Ans :=
  (x.2.2, (x.1, o), x.2.1)

variable (rd : Reader E S.short P) (u : Draws P) (g : S.short.Streams) (o : Option S.short.Named) (x : Below Y Z)

theorem midL_low (c) : midL X I opens Z rd u (.inl c) x = (low opens Z u c x.2.2).map fun r => (r.1, x.1, x.2.1, r.2) := rfl
theorem midL_down (c) : midL X I opens Z rd u (.inr c) x =
    (lawWith (beside Y.law (readL (rd x.2.2.2) c)) (code X I c x.1) x.2.1).map fun r => (r.1.1, r.1.2, r.2, x.2.2) := rfl
theorem midL_fix (n) : midL X I opens Z rd u (.inr (.fix n)) x = .pure ((), { x.1 with known := some fun _ => x.1.hid }, x.2) :=
  PMF.pure_map _ _

/-- The engine on stored keys. -/
theorem onRuns_eq : under (under (low opens Z u) (keeps Y.law)) (onRuns T X I F) = midL X I opens Z (fun s => value T F (seen u s)) u := by
  funext c x
  rcases c with c | c
  · have := under_keeps_inl Y.law (low opens Z u) c x.2.1 x.2.2
    simp only [midL, under, onRuns, lawWith, PMF.map_bind, PMF.pure_map] at this ⊢
    rw [this, PMF.bind_map]; rfl
  · have look (c : P.Look) (H : Tab Y.Ans) :
        Still (under (low opens Z u) (keeps Y.law)) (H, x.2.2) (.ask (.inl (.inr c)) .ret) (seen u x.2.2.2 c) :=
      Still.ask ((under_keeps_inl ..).trans (by rw [low_look, PMF.pure_map]; rfl)) id
    rw [midL_down, under, onRuns, parties_eq]
    refine (congrArg (PMF.map _) (via_beside (ν := Y.law) (a := readL (value T F (seen u x.2.2.2)) c) (·, x.2.2)
      (fun z H => (lawWith_one ..).trans (under_keeps_inr ..)) (fun y H => ?_) _ x.2.1)).trans (PMF.map_comp ..)
    simp only [route, readL]
    cases whose c y.1
    exacts [Still.pure _, fromRun_still T F (look · H) ..]

theorem midR_low (c) : midR T X I F F₀ opens Z C u g (.inl c) (emb Z o x) =
    (low opens Z u c x.2.2).map fun r => (r.1, emb Z o (x.1, x.2.1, r.2)) := by
  simp only [midR, under, onNames, lawWith_map]
  rw [lawWith_via_still (g := u) fun z => Still.ask (h := fun x t => lawWith (keyedOn X I F₀ C g) (answering u x) t) rfl id]
  simp only [Setup.Proof.Stored.low, PMF.map_comp]; rfl
theorem midR_fix (n) : midR T X I F F₀ opens Z C u g (.inr (.fix n)) (emb Z o x) = .pure ((),
    emb Z (some (o.getD (Setup.Proof.Feed.named T F u n x.2.2.2))) ({ x.1 with known := some fun _ => x.1.hid }, x.2)) := by
  have a (k t) : keyedOn X I F₀ C g (.fix k) t = .pure ((), ({ t.1.1 with known := some fun _ => t.1.1.hid }, some (t.1.2.getD k)), t.2) :=
    PMF.pure_map _ _
  simp only [midR, under, onNames, lawWith, a, PMF.pure_bind, PMF.pure_map, answering, lawWith_pure, lawWith_call]
  rfl

/-- The calls of the engine on named keys. -/
def routed (k : S.short.Named) : (c : Query S) → S.Solving (Query.Ans S c) :=
  route (fun z => call (R := Two Y.Ans S.short.Ans) (.inl z)) fun _ l =>
    if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l) else pure (k.at F₀ l)

theorem midR_pass {d : Down S P} {a : S.Act} (f : a.Ans → d.Ans)
    (e : ∀ s, onNames T F opens Z (.inr d) s = .ask (.inl a) fun r => .ret (f r, s))
    (e' : (fun r => (f r.1, r.2)) <$> opened X I C F₀ a (x.1, o) =
      (fun r => (r.1, r.2, o)) <$> (code X I d x.1).via (routed F₀ C (o.getD (Classical.arbitrary _)))) :
    midR T X I F F₀ opens Z C u g (.inr d) (emb Z o x) =
      (lawWith (beside Y.law (readR F₀ C g (o.getD (Classical.arbitrary _)))) (code X I d x.1) x.2.1).map
        fun r => (r.1.1, emb Z o (r.1.2, r.2, x.2.2)) := by
  have b := via_beside (h := fun x t => lawWith (ro Y.law) (answering g x) t) (ν := Y.law)
    (a := readR F₀ C g (o.getD (Classical.arbitrary _))) id
    (k := routed F₀ C (o.getD (Classical.arbitrary _)))
    (fun z H => (lawWith_call ..).trans ((lawWith_call ..).trans (PMF.map_id _).symm)) (fun y H => by
      simp only [routed, route, readR, Setup.Proof.Feed.given]
      split_ifs
      exacts [lawWith_call .., Still.pure _]) (code X I d x.1) x.2.1
  have c := congrArg (fun p => lawWith (fun x t => lawWith (ro Y.law) (answering g x) t) p x.2.1) e'
  simp only [lawWith_map] at c
  have c' := congrArg (PMF.map fun r => (r.1.1, x.2.2, r.1.2, r.2)) (c.trans (congrArg _ b))
  simp only [PMF.map_comp] at c'
  refine Eq.trans ?_ c'
  simp only [midR, under, e, lawWith, answering, lawWith_call, PMF.map_bind, PMF.pure_map, keyedOn, PMF.bind_map,
    Function.comp_apply]
  rfl

theorem midR_down {d : Down S P} (hd : ∀ n, d ≠ .fix n) : midR T X I F F₀ opens Z C u g (.inr d) (emb Z o x) =
    (lawWith (beside Y.law (readR F₀ C g (o.getD (Classical.arbitrary _)))) (code X I d x.1) x.2.1).map
      fun r => (r.1.1, emb Z o (r.1.2, r.2, x.2.2)) := by
  rcases d with n | ⟨c, r⟩ | ⟨i, z⟩ | ⟨i, m, a, y⟩ | z | ⟨i, n, v, r⟩
  · exact absurd rfl (hd n)
  · refine midR_pass T X I F F₀ opens Z C u g o x (a := .run c) id (fun _ => rfl) ((id_map _).trans ?_)
    by_cases hc : Void c
    · rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · rw [code_run X I hc, routed, step_via]
      cases c <;> first | rfl | exact absurd (.inl ⟨_, rfl⟩) hc | exact absurd (.inr ⟨_, rfl⟩) hc
  · refine midR_pass T X I F F₀ opens Z C u g o x (a := .draw i z) id (fun _ => rfl) ((id_map _).trans ?_)
    rw [code, routed, salted_via]; rfl
  · refine midR_pass T X I F F₀ opens Z C u g o x (a := .read a y) id (fun _ => rfl) ((id_map _).trans ?_)
    rw [code, via_map, routed, stream_via, Functor.map_map]; rfl
  · exact midR_pass T X I F F₀ opens Z C u g o x (a := .hash z) id (fun _ => rfl) rfl
  · refine midR_pass T X I F F₀ opens Z C u g o x (a := .clock i n v) id (fun _ => rfl) ((id_map _).trans ?_)
    rw [code, via_map, clocked_via, routed, stream_via, Functor.map_map]; rfl

/-! ## The world of the solvers -/

/-- The oracle beside fixed answers and a fixed table. -/
def under₂ (G : ByName S.short P) (u : Draws P) := fun x t =>
  lawWith (fun x t => lawWith (ro Y.law) (answering (Y := fun z : P.Dg × S.short.Label => S.short.Ans z.2) G x) t) (answering u x) t
/-- The state of this world. -/
def embM (x : Below Y Z) : ((Z.σ × P.Func) × E.Real) × Tab Y.Ans := ((x.2.2, x.1), x.2.1)

theorem openRead_still (G : ByName S.short P) (s : P.Func) (H i m l) :
    Still (under₂ G u) H (openRead T F C s i m l) (readM T F C G u s i m l) := by
  unfold openRead readM
  split_ifs
  · exact Still.ask (h := under₂ G u) (x := .inl (.inr _)) (lawWith_call ..) id
  · refine fromRun_still T F (fun c => ?_) i m l
    unfold Still
    rw [lawWith_via_still (g := u) fun z => Still.ask (h := under₂ G u) rfl id, fixed_map, step_look, PMF.pure_map, PMF.pure_map]

theorem onBoth_eq (G : ByName S.short P) (c) : under (under₂ G u) (onBoth T X I F opens Z C) c (embM Z x) =
    (midL X I opens Z (readM T F C G u) u c x).map fun r => (r.1, embM Z r.2) := by
  rcases c with c | c
  · simp only [under, onBoth, lawWith_map]
    rw [lawWith_via_still (g := u) fun z => Still.ask (h := under₂ G u) rfl id]
    simp only [midL, Setup.Proof.Stored.low, PMF.map_comp]; rfl
  · rw [midL_down, under, onBoth, parties_eq, lawWith_map]
    have := via_beside (h := under₂ G u) (ν := Y.law) (a := readL (readM T F C G u x.2.2.2) c) id
      (k := route (fun z => .ask (.inl (.inl z)) .ret) fun j l => (whose c j).elim (pure (Classical.arbitrary _)) (openRead T F C x.2.2.2 j · l))
      (fun z H => (lawWith_one ..).trans ((lawWith_call ..).trans ((lawWith_call ..).trans (PMF.map_id _).symm)))
      (fun y H => by
        simp only [route, readL]
        cases whose c y.1
        exacts [Still.pure _, openRead_still T F C u G _ H ..]) (code X I c x.1) x.2.1
    refine (congrArg (fun z => PMF.map _ (PMF.map _ z)) this).trans ?_
    simp only [PMF.map_comp]; rfl

/-! ## The gate -/
section Gate
variable {σ : Type} {h : (c : (B ⊕ P.Look) ⊕ Down S P) → σ → PMF (Two (Two RB Look.Ans) Down.Ans c × σ)} (t : Gate E P) {s : σ}
  {val : (c : P.Look) → c.Ans}

omit [E.Chosen] in
theorem pass (c) : (lawWith h ((·, t) <$> .ask c .ret) s).map (fun r => (r.1.1, r.1.2, r.2)) = (h c s).map fun r => (r.1, t, r.2) := by
  rw [lawWith_map, lawWith_one, PMF.map_comp]; rfl
theorem gate_message (c : B) : under h (gate T) (.inl (.inl c)) (t, s) = (h (.inl (.inl c)) s).map fun r => (r.1, t, r.2) := pass t _
theorem gate_look (e : ∀ c, h (.inl (.inr c)) s = .pure (val c, s)) (c : P.Look) :
    under h (gate T) (.inl (.inr c)) (t, s) = .pure ((looked T val t c).1, (looked T val t c).2, s) := by
  have st (c : P.Look) : Still h s (.ask (.inl (.inr c)) .ret) (val c) := Still.ask (e c) id
  rcases c with m | ⟨m, l, y⟩ <;> simp only [under, gate, Setup.Setting.gate, looked]
  · refine (congrArg (PMF.map _) (still_map (st (.result m)) _)).trans ((PMF.pure_map _ _).trans ?_)
    cases val (.result m) <;> rfl
  · split_ifs
    · rw [(st _).seq]
      cases val (.result m) with
      | none => exact PMF.pure_map _ _
      | some a =>
        dsimp only [Option.elim]
        split_ifs
        · exact PMF.pure_map _ _
        · rw [still_map (st _) _, PMF.pure_map]; rfl
    · rw [still_map (st _) _, PMF.pure_map]
theorem gate_admit (e : ∀ c, h (.inl (.inr c)) s = .pure (val c, s)) (i m) :
    under h (gate T) (.inr (.admit i m)) (t, s) = (val (.result m)).elim (.pure ((), t, s)) fun a =>
      if Admits T t i a then (h (.inr (.fix a.name)) s).map fun r => (r.1, admitted t i m a.name, r.2) else .pure ((), t, s) := by
  simp only [under, gate, Setup.Setting.gate]
  refine (congrArg (PMF.map _) ((Still.ask (e (.result m)) id).seq _)).trans ?_
  cases val (.result m) with
  | none => exact PMF.pure_map _ _
  | some a =>
    dsimp only [Option.elim, id]
    by_cases c : Admits T t i a
    · rw [if_pos c, if_pos (show _ ∧ _ from c)]; exact pass _ _
    · rw [if_neg c, if_neg (show ¬ (_ ∧ _) from c)]; exact PMF.pure_map _ _
end Gate

/-- A call of the engine is refused, or it is handed on once, under every host. -/
theorem gate_host {c : Top S P} (hc : ∀ i m, c ≠ .admit i m) (t : Gate E P) :
    (∃ a, ∀ (σ : Type) (h : (c : (B ⊕ P.Look) ⊕ Down S P) → σ → PMF (Two (Two RB Look.Ans) Down.Ans c × σ)) s,
      under h (gate T) (.inr c) (t, s) = .pure (a, t, s)) ∨
    ∃ d f, Passes t c d f ∧ ∀ (σ : Type) (h : (c : (B ⊕ P.Look) ⊕ Down S P) → σ → PMF (Two (Two RB Look.Ans) Down.Ans c × σ)) s,
      under h (gate T) (.inr c) (t, s) = (h (.inr d) s).map fun r => (f r.1, t, r.2) := by
  rcases gate_top (RB := RB) T hc t with ⟨a, e⟩ | ⟨d, f, p, e⟩
  · exact .inl ⟨a, fun _ h s => by rw [under, e]; exact PMF.pure_map _ _⟩
  · exact .inr ⟨d, f, p, fun _ h s => by simp only [under, e, lawWith, PMF.map_bind, PMF.pure_map]; rfl⟩

end SeedEngine.Specified.Proof.Join
