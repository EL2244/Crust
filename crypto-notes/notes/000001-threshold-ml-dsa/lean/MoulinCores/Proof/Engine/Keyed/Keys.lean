import MoulinCores.Proof.Engine.Keyed.Swap

/-! # Second kind on keys: keys give way to uniform pads and pieces -/
noncomputable section
namespace MoulinCores.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire (Label Message Table look)
open SeedEngine.Keyed (answering mixed)
open Run.Frame Frame.Supply Enters
open Run.Swap (lift calls_aside calls_port inCode same_aside)
open Stack (blend exposedBare)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C') (L : Later K) {B α : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (ν : Vec 5 Short → PMF Pair) (N : Counts)
  (P : Opened → Player K B RB (Bytes × Sig))

/-- The functionality, with each entry handed in at its call. -/
def star : Env (F.setting C C').Both (Both.Ans _) := ⟨Below X, (func X.profile X.matching).start, passed X⟩
theorem star_law (x : Prog (F.setting C C').Both (Both.Ans _) α) : (func X.profile X.matching).law (x.via (passing fun _ => ())) = (star X).law x := by
  simp only [Env.law, lawWith_via]; rfl
/-- The answers to calls of the ports or of the functionality, and to pads. -/
abbrev Open {Q : Type} (A : Q → Type) : Q ⊕ Pad p (F.Dg × p.Crew) → Type := Two A (Pad.Val F.rings)
/-- The run, where a pad of two honest holders is a call. -/
def opened' : Prog (K.Port B ⊕ Pad p (F.Dg × p.Crew)) (Open (Port.Ans RB)) (Prop × List (Title F.Dg)) := (run L ν N P).via fun
  | .inl c => call (R := Open (Port.Ans RB)) (.inl c)
  | .inr z => if z.2.1 ∈ quiet C then call (R := Open (Port.Ans RB)) (.inr z.2) else pure (L.pad z.1 z.2)
theorem bare_eq (out) : bare X L ν N opens Z out P = out <$> K.exposed X opens Z (opened' L ν N P) := by
  unfold bare opened'
  congr 3; funext c; cases c <;> rfl
theorem exposed_same : (exposedBare K X opens Z (opened' L ν N P)).Same (sample (K.lots Z) >>= fun w => sample (unif K.streams.long.Streams) >>= fun g =>
    (middle X L opens Z w ν N P).via (hid L g (fun c => call (R := Open (Both.Ans _)) (.inl c)) fun _ z => call (R := Open (Both.Ans _)) (.inr z))) := by
  refine (Stack.lots_blend Z L.own _).trans (.of_eq (congrArg _ (funext fun w => congrArg _ (funext fun g => ?_))))
  rw [← swap, opened', serve_via]
  refine congrArg (fun h => Prod.fst <$> (run L ν N P).serve h (K.first Z w)) (funext₂ fun c s => ?_)
  rcases c with c | z
  · exact serve_call ..
  · simp only [below]
    split <;> rfl
/-- The answers to the calls of the middle game, under the keys `k` and the streams `g`. -/
def keyed (k : Sym2 p.Party → L.Key) (g : K.streams.long.Streams) :
    (c : ((F.setting C C').Both ⊕ Pad p (F.Dg × p.Crew)) ⊕ F.Dg) → Prog (F.setting C C').Both (Both.Ans _) (Mid F C C' c)
  | .inl (.inl c) => call c | .inl (.inr z) => pure (L.pad (k z.1) z) | .inr d => pure (seedPieces L g d)
theorem goal_middle : Specified.goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (game L ν N P)) =
    (star X).Pr (sample (K.lots Z) >>= fun w => sample (unif K.streams.long.Streams) >>= fun g =>
      Prod.fst <$> (middle X L opens Z w ν N P).via (keyed L (pairKey L g) g)) := by
  rw [Stack.goal_bare, ← (via_sample (passing fun _ => ()) (K.lots Z)), ← via_bind, Env.Pr, star_law, ← Env.Pr]
  refine ((Stack.lots_blend Z L.own _).trans (.of_eq (congrArg _ (funext fun w => congrArg _ (funext fun g => ?_))))).pr _
  have := swap X L opens Z w g ν N call (fun k z => pure (L.pad k z)) P
  rw [show hid L g call (fun k z => pure (L.pad k z)) = keyed L (pairKey L g) g from funext (by rintro ((_ | _) | _) <;> rfl)] at this
  rw [← this, game, serve_map, serve_via, Functor.map_map, Functor.map_map]
  refine congrArg (fun h => (fun r => r.1.1) <$> (run L ν N P).serve h (K.first Z w)) (funext₂ fun c s => ?_)
  rcases c with c | z
  · exact (serve_call ..).trans (via_self _).symm
  · simp only [below, ite_self]; rfl
/-- A uniform key for each pair. -/
abbrev pairKeys : PMF (Sym2 p.Party → L.Key) := @unif _ (@Pi.instFintype _ _ (fun a b => propDecidable (a = b)) _ _) _
theorem mixed_middle : (func X.profile X.matching).law (mixed L.pad (·.1) ∅ (bare X L ν N opens Z Prod.fst P)) =
    (star X).law (sample (pairKeys L) >>= fun k => sample (K.lots Z) >>= fun w => sample (unif K.streams.long.Streams) >>= fun g =>
      Prod.fst <$> (middle X L opens Z w ν N P).via (keyed L k g)) := by
  rw [Streams.mixed_none, Env.law_sample_seq, Env.law_sample_seq]
  congr 1; funext k
  have := Stack.exposed_law K X opens Z (opened' L ν N P) (h := fun c (t : Unit) => (·, t) <$> answering (fun z => L.pad (k z.1) z) c)
    (fun _ _ => rfl) (fun _ _ => trivial) ()
  simp only [serve_still, Functor.map_map, id_map'] at this
  rw [bare_eq, via_map, Env.law_map, this, star_law, ← Env.law_map]
  refine (((exposed_same X L opens Z ν N P).via _).map _ |>.trans (.of_eq ?_)).env_law _
  simp only [via_bind, via_sample, map_bind, via_via]
  congr; funext w; congr; funext g; congr; funext c
  rcases c with (_ | _) | _ <;> rfl
/-- **Layer keys of honest pairs are uniform.** -/
theorem goal_mixed (cut : (unif _).map L.cut = unif L.Key) :
    Specified.goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (game L ν N P)) =
      (func X.profile X.matching).Pr (mixed L.pad (·.1) ∅ (bare X L ν N opens Z Prod.fst P)) := by
  rw [goal_middle, Env.Pr, Env.Pr, mixed_middle]
  congr 2
  refine ext_mean fun φ => ?_
  simp only [Env.law_sample_seq, mean_bind]
  rw [mean_comm (pairKeys L)]
  refine congrArg _ (funext fun w => @Streams.mean_cut _ _ _ K.streams.long.Ans (Keying.fin _) (Keying.some _) _ _ _ _
    (fun a : Sym2 p.Party => .inr (.inr (.inl a), L.label)) (fun a b e => by cases e; rfl) (fun _ => L.cut) (fun _ => cut)
    (fun k g => mean ((star X).law (Prod.fst <$> (middle X L opens Z w ν N P).via (keyed L k g))) φ) fun k g a v => ?_)
  refine congrArg (fun h => mean ((star X).law (Prod.fst <$> (middle X L opens Z w ν N P).via h)) φ) (funext fun c => ?_)
  rcases c with (_ | _) | d
  exacts [rfl, rfl, congrArg (fun y => Prog.ret (L.pieces d y)) (update_of_ne (by rintro ⟨⟩) _ _)]
theorem bare_quiet (out) : (bare X L ν N opens Z out P).Calls (Sum.elim (fun _ => false) fun z => z.1 ∉ quiet C) 0 := by
  rw [bare_eq, Stack.exposed_eq]
  refine Calls.map (Calls.sample_bind fun w => Calls.map (Stack.serve_one (o := Sum.elim (fun _ => false) fun z => z.1 ∉ quiet C) ?_
    (Stack.via_none ?_ _ 0) _))
  · rintro (c | z) s
    exacts [Stack.via_none (fun _ => Calls.call_zero rfl 0) _ _, (Calls.call _).map]
  · rintro (c | z)
    · exact Calls.call_zero rfl 0
    · dsimp only
      split
      · next h => exact Calls.call_zero (by simp [h]) 0
      · trivial
theorem middle_calls {r : ℕ} (h : ∀ w, (P w).Calls (fun | .inr (.inl (.late (.act _ (.release ..)) _)) => true | _ => false) r) (w) :
    (middle X L opens Z w ν N P).Calls Sum.isRight r := by
  have none {Q β : Type} {A : Q → Type} {g : (c : Q) → F.Code _ (Mid F C C') (A c)} (hg : ∀ c, (g c).Calls (inCode Sum.isRight) 0) (x : Prog Q A β) (n) :
      (x.via g).Calls (inCode Sum.isRight) n := Stack.via_none hg x n
  refine calls_aside _ (calls_aside _ (Calls.sample_bind fun key => Calls.sample_bind fun o => Calls.bind_le (a := r) (b := 0)
    (Stack.serve_one ?_ (h o) _) (fun r => Calls.bind_le (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) (fun _ => Calls.pure _ 0) le_rfl) le_rfl))
  have early (c) (u : St Z) (n) : (lifted (fun c => call (R := Mid F C C') (.inl (.inl c))) (common X L opens Z w ν N key c u)).Calls (inCode Sum.isRight) n :=
    none (by rintro ((c | z) | z); exacts [calls_port (Calls.call_zero rfl 0), Calls.call_zero rfl 0, Calls.call_zero rfl 0]) _ _
  rintro (z | x | j) u
  · exact (early ..).map
  · rcases late_or x with hx | ⟨y, m, rfl⟩
    · rw [host_early X L opens Z w ν N key _ _ hx]; exact (early ..).map
    · rw [hostBy, lateBy]
      refine Calls.ite (Calls.bind_le (a := 0) (b := (isRelease y).toNat) (none (by rintro (z | z); exacts [Calls.call_zero rfl 0, trivial]) _ _) (fun r => ?_) ?_) trivial
      · dsimp only
        rcases hb : (booked L Z w y u.1 r).2 with _ | ⟨⟨j, l⟩, req⟩
        · trivial
        · refine Calls.bind_le (b := 0) (send_calls _ _ _ _ _ _ (fun _ => rfl) l (fun i => ?_) (U₀ := C') (k := 1) (fun U => ?_) fun a v e => ?_)
            (fun _ => trivial) le_rfl
          · cases l <;> exact Calls.ite (calls_port (Calls.call_zero rfl 0)) trivial
          · split
            exacts [calls_port (Calls.call_one _), trivial]
          · rw [(booked_some L Z w hb).2 a v e]
      · rcases y with _ | _ | ⟨_, y⟩ | _ | _
        case act => cases y <;> rfl
        all_goals rfl
  · exact (early ..).map
/-- **Pieces of the hidden seed cost `δ` for each Release.** -/
theorem clean_le {r : ℕ} {δ : ℝ} (near : ∀ d, statDist ((unif _).map (L.pieces d)) (unif _) ≤ δ)
    (h : ∀ w, (P w).Calls (fun | .inr (.inl (.late (.act _ (.release ..)) _)) => true | _ => false) r) :
    (func X.profile X.matching).Pr (aside (fun z : Pad p (F.Dg × p.Crew) => unif (z.Val F.rings)) (bare X L ν N opens Z (Clean L) P)) ≤
      starPr X (sample (K.lots Z) >>= fun w => closed X L opens Z w ν N P) + r * δ := by
  let E := (star X).served (keeps fun z : Pad p (F.Dg × p.Crew) => unif (z.Val F.rings)) fun _ => none
  have serve (y : Prog _ (Open (Both.Ans (F.setting C C'))) Prop) : (star X).Pr (aside (fun z : Pad p (F.Dg × p.Crew) => unif (z.Val F.rings)) y) = E.Pr y := by
    rw [Env.Pr, Env.Pr, aside, Env.law_serve]
  have main := @Streams.aside_near _ K.streams.long.Label F.Dg _ K.streams.long.Ans (fun _ => F.rings.Secrets) (Keying.fin _) (Keying.some _) _ _
    (fun d => .inr (.inl C', L.release d)) (fun a b e => L.release.injective (congrArg Prod.snd (Sum.inr.inj e))) L.pieces δ
    ((statDist_nonneg _ _).trans (near (Classical.arbitrary _))) near E (sample (K.lots Z) >>= fun w => Clean L <$> middle X L opens Z w ν N P) r
    (Calls.sample_bind fun w => (middle_calls X L opens Z ν N P h w).map)
  refine le_of_eq_of_le ?_ (main.trans_eq ?_)
  · have := Stack.exposed_law K X opens Z (opened' L ν N P) (h := keeps fun z : Pad p (F.Dg × p.Crew) => unif (z.Val F.rings)) (fun _ _ => rfl)
      (fun l t => Stack.calls_keeps _ touches (.inr l) t) fun _ => none
    rw [bare_eq, ← aside_map, Env.Pr, Env.law_map, aside, this, star_law, ← Env.law_map, ← aside, aside_map, ← Env.Pr, serve]
    refine (((exposed_same X L opens Z ν N P).map _).trans (.symm ((@Streams.aside_eager _ _ _ _ K.streams.long.Ans (Keying.fin _) (Keying.some _) _ _ _).trans ?_))).pr E
    simp only [via_bind, via_sample, map_bind, via_via, via_map]
    refine (Same.sample_swap _ _ _).trans (.of_eq ?_)
    congr; funext w; congr; funext g; congr; funext c
    rcases c with (_ | _) | _ <;> rfl
  · rw [← serve, starPr, Env.Pr, Env.Pr, star_law]; rfl

theorem stepKeys : StepKeys := fun p F C C' K X L N ν B RB opens Z P r δ ok h => by
  have a := SeedEngine.Keyed.Proof.eachKey _ _ _ _ _ _ (func X.profile X.matching) L.pad (·.1) ∅ (quiet C) (bare X L ν N opens Z Prod.fst P) (empty_subset _)
  have b := (Streams.mixed_all L.pad (·.1) (quiet C) (D := bare X L ν N opens Z Prod.fst P)
    ((bare_quiet X L opens Z ν N P Prod.fst).of_le (by rintro (_ | _) y <;> simpa using y))).pr (func X.profile X.matching)
  have c := (func X.profile X.matching).pr_le_add_of_imp (aside (fun z : Pad p (F.Dg × p.Crew) => unif (z.Val F.rings)) (K.exposed X opens Z (opened' L ν N P)))
    (A := Prod.fst) (B := Clean L) (C := fun o => ∃ t ∈ o.2, ∃ t' ∈ o.2, t ≠ t' ∧ (L.digest t = L.digest t' ∨ L.name t = L.name t'))
    fun o _ y => (Classical.em _).elim .inr fun z => .inl ⟨y, z⟩
  have d := clean_le X L opens Z ν N P ok.pieces h
  simp only [aside_map, ← bare_eq] at c
  rw [goal_mixed X L opens Z ν N P ok.cut, error]
  simp only [sdiff_empty] at a
  linarith

end MoulinCores.Run.Keyed
