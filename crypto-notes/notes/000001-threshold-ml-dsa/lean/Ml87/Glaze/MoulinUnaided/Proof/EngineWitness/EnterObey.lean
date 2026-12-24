import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterHop
-- A copy of `MoulinUnaided.Proof.EngineWitness.EnterObey`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Setup} {α β γ : Type} {old : Prop} {es es' : List (Option Echo)}

def Deaf (old : Prop) (e : Option Echo) (k : Got G → β) : Prop :=
  (e ≠ some .one → ∀ r x, k { r with given := x } = k r) ∧
    (¬ old ∨ e = none ∨ e = some .four → ∀ r c, k { r with coin := c } = k r)
def Obeys (old : Prop) : PartyProg G (Option α) → List (Option Echo) → (List (Got G) → α → Prop) → Prop
  | .ret a, es, Post => ∀ x ∈ a, es = [] ∧ Post [] x
  | .coin _ k, es, Post => ∀ i, Obeys old (k i) es Post
  | .ask (.draw _) k, es, Post => ∀ z, Obeys old (k z) es Post
  | .ask (.send m) k, es, Post => ∃ es', es = m.echo :: es' ∧ Deaf old m.echo k ∧
    ∀ r, Obeys old (k r) es' fun rs => Post (r :: rs)
def Stop.Obeys (old : Prop) (r : Stop G (Option α)) (es : List (Option Echo)) (Post : List (Got G) → α → Prop) : Prop :=
  match r with
  | .inl a => ∀ x ∈ a, es = [] ∧ Post [] x
  | .inr (m, k) => ∃ es', es = m.echo :: es' ∧ Deaf old m.echo k ∧ ∀ r, Enter.Obeys old (k r) es' fun rs => Post (r :: rs)
theorem Obeys.hops {p : PartyProg G (Option α)} {r Post} (h : Hops p r) (hp : Obeys old p es Post) : r.Obeys old es Post := by
  induction h with
  | ret a => exact hp
  | coin i _ ih => exact ih (hp i)
  | draw z _ _ ih => exact ih (hp z)
  | fly m k => exact hp
theorem Deaf.comp {e} {k : Got G → β} (h : Deaf old e k) (f : β → γ) : Deaf old e fun r => f (k r) :=
  ⟨fun he r x => congrArg f (h.1 he r x), fun he r c => congrArg f (h.2 he r c)⟩
theorem Obeys.bind_mem {p : PartyProg G (Option α)} {F : Option α → PartyProg G (Option β)} (hn : F none = pure none) {P Q}
    (hp : Obeys old p es P) (hf : ∀ rs a, P rs a → Obeys old (F (some a)) es' fun rs' => Q (rs ++ rs')) :
    Obeys old (p >>= F) (es ++ es') Q := by
  induction p generalizing es P Q with
  | ret a =>
    cases a with
    | none => show Obeys old (F none) _ _; rw [hn]; exact fun _ h => nomatch h
    | some a => obtain ⟨rfl, h⟩ := hp a rfl; exact hf [] a h
  | coin n k ih => exact fun i => ih i (hp i) hf
  | ask x k ih =>
    cases x with
    | draw l => exact fun z => ih z (hp z) hf
    | send m =>
      obtain ⟨es, rfl, hd, hp⟩ := hp
      exact ⟨_, rfl, hd.comp (· >>= F), fun r => ih r (hp r) fun rs a h => hf (r :: rs) a h⟩
theorem Obeys.bind {p : Steps G α} {f : α → Steps G β} {P Q} (hp : Obeys old p.run es P)
    (hf : ∀ rs a, P rs a → Obeys old (f a).run es' fun rs' => Q (rs ++ rs')) : Obeys old (p >>= f).run (es ++ es') Q :=
  Obeys.bind_mem (F := fun | some a => (f a).run | none => pure none) rfl hp hf
theorem obeys_pure {a : α} {Post : List (Got G) → α → Prop} (h : Post [] a) : Obeys old (pure a : Steps G α).run [] Post :=
  fun _ e => Option.some.inj e ▸ ⟨rfl, h⟩
theorem obeys_lift {q : PartyProg G β} (hq : Quiet q) {f : β → Steps G α} {Post} (hf : ∀ x, Obeys old (f x).run es Post) :
    Obeys old (OptionT.lift q >>= f).run es Post := by
  rw [run_lift_bind]
  induction q with
  | ret a => exact hf a
  | coin n k ih => exact fun i => ih i (hq i)
  | ask x k ih =>
    cases x with
    | draw l => exact fun z => ih z (hq.2 z)
    | send m => exact absurd hq.1 (by simp)
theorem obeys_guard {c : Prop} [Decidable c] {f : Unit → Steps G α} {Post} (hf : Obeys old (f ()).run es Post) :
    Obeys old (guard c >>= f).run es Post := by
  unfold guard
  split
  · exact hf
  · exact fun _ h => nomatch h
theorem obeys_call {m : Sent G} {f : Got G → Steps G α} {Post} (hd : Deaf old m.echo f)
    (hf : ∀ r, Obeys old (f r).run es fun rs => Post (r :: rs)) :
    Obeys old (OptionT.lift (Coin.call (Port.send m) : PartyProg G _) >>= f).run (m.echo :: es) Post := ⟨_, rfl, hd, hf⟩
theorem obeys_fly {D : Scene G} {j n} {m : Sent G} {f : Got G × Scene G → Steps G α} {Post}
    (hd : ∀ D', Deaf old m.echo fun r => f (r, D'))
    (hf : ∀ r V, Obeys old (f (r, { D with V := V })).run es fun rs => Post (r :: rs)) :
    Obeys old (D.exchange j n m >>= f).run (m.echo :: es) Post := by
  unfold Scene.exchange
  simp only [bind_assoc, pure_bind]
  refine obeys_call ⟨fun he r x => ?_, fun he r c => ?_⟩ fun r => obeys_guard (hf r _)
  · exact congrArg (_ >>= fun _ => ·) ((hd _).1 he r x)
  · exact congrArg (_ >>= fun _ => ·) ((hd _).2 he r c)
theorem obeys_opening (ho : old) {e : Echo} (h4 : e ≠ .four) {c} {f : Coins G → Steps G α} {Post}
    (hf : ∀ r c, Obeys old (f c).run es fun rs => Post (r :: rs)) : Obeys old (opening e c >>= f).run (some e :: es) Post :=
  ⟨_, rfl, ⟨fun _ _ _ => rfl, fun h => by simp [ho, h4] at h⟩, fun r => hf r r.coin⟩
theorem obeys_toss {f : Coins G → Steps G α} {Post} (hf : ∀ x, Obeys old (f x).run es Post) :
    Obeys old (toss >>= f).run es Post := obeys_lift (Quiet.unif _) hf
theorem obeys_shows (D : Scene G) (j σ given) (P : Rounds G (Option β)) {n say} (h seen) (hP : Runs P n) (hL : P.Lists say)
    {f : Option β × Heard G × List (Form × Moulin.Engine.Fq) → Steps G α} (hn : ∀ h s, f (none, h, s) = failure) {Post}
    (hf : ∀ b h' s rs, Obeys old (f (some b, h', s)).run es fun rs' => Post (rs ++ rs')) :
    Obeys old (D.shows j σ given P h seen >>= f).run (List.replicate n none ++ es) Post := by
  induction P generalizing n say h seen Post with
  | done b =>
    rw [Scene.shows, pure_bind]
    cases b with
    | none => rw [hn]; exact fun _ h => nomatch h
    | some b => obtain rfl := hP rfl; exact hf b h seen []
  | step toss y v k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hP.1; omega⟩
    obtain ⟨rfl, -, hL⟩ := hL
    rw [Scene.shows]
    simp only [bind_assoc]
    exact obeys_call ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ fun r =>
      obeys_guard (ih _ _ _ (hP.2 _) (hL _) fun b h' s rs => hf b h' s (r :: rs))

theorem quiet_six {p : PartyProg G ℤ} (hp : Quiet p) : Quiet (family fun _ : Fin 2 => family fun _ : Fin 1 => elt 1 p) :=
  Quiet.family fun _ => Quiet.family fun _ => Quiet.elt 1 hp
attribute [local irreducible] Obeys family elt Quiet
variable {n : ℕ}
theorem obeys_middle (ho : old) (D : Scene G) (hL : D.L.Fits D.t) (hP : Plain D.t D.L n) (j σ given lo) (r : Got G) :
    Obeys old (D.middle j σ given lo r).run (List.replicate n none ++ [some .two]) fun _ x => x.1.given = given := by
  unfold Scene.middle
  exact obeys_shows D j σ given _ _ _ (hP.runs.2 _ _) (hL.lists _ _) (fun _ _ => rfl) fun b h' s rs =>
    obeys_toss fun c => obeys_opening ho (by simp) fun r' c => obeys_pure rfl
def Keeps (rs : List (Got G)) (a : Kept G) : Prop := ∃ r1 r2 rest, rs = r1 :: r2 :: rest ∧ a.given = r2.given
def early (t : Moulin.Engine.Task G) (n : ℕ) : List (Option Echo) :=
  none :: some .one :: (if t.to.isSome then some .four else none) :: (List.replicate n none ++ [some .two])
theorem obeys_front (ho : old) (D : Scene G) (hL : D.L.Fits D.t) (hP : Plain D.t D.L n) (j x m) :
    Obeys old (D.front j x m).run (early D.t n) fun rs F => Keeps rs F.kept := by
  unfold Scene.front
  refine obeys_fly (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) fun r1 V => ?_
  dsimp only [liftM_eq]
  refine obeys_lift (quiet_six (Quiet.draw _)) fun ga => obeys_toss fun c => ?_
  refine obeys_fly (fun _ => ⟨fun h => (h rfl).elim, fun h => by simp [ho] at h⟩) fun r2 V => ?_
  dsimp only [liftM_eq]
  refine obeys_guard (obeys_lift (Quiet.unif _) fun u => ?_)
  refine obeys_lift (Quiet.family fun _ => Quiet.elt _ (Quiet.draw _)) fun pm => ?_
  unfold Scene.products
  simp only [bind_assoc, pure_bind]
  refine obeys_guard (obeys_fly (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) fun r3 V => obeys_guard ?_)
  rw [← List.append_nil (List.replicate _ _ ++ _)]
  exact (obeys_middle ho _ (by exact hL) (by exact hP) j _ _ _ r3).bind fun rs a h => obeys_pure ⟨_, _, _, rfl, h⟩
theorem obeys_back (ho : old) (F : Front G) (j x m mw me) :
    Obeys old (F.back j x m mw me toss).run [none, some .three, none] fun _ a => a = F.kept := by
  unfold Front.back Scene.finish
  simp only [bind_assoc, liftM_eq]
  refine obeys_guard (obeys_lift (quiet_six (Quiet.cube _)) fun cu => ?_)
  refine obeys_lift (quiet_six (Quiet.draw _)) fun ga => ?_
  refine obeys_fly (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) fun r V => obeys_toss fun c => ?_
  refine obeys_opening ho (by simp) fun r c => obeys_guard (obeys_guard ?_)
  exact obeys_fly (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) fun r V => obeys_guard (obeys_pure rfl)
theorem obeys_member (ho : old) (D : Scene G) (hL : D.L.Fits D.t) (hP : Plain D.t D.L n) (j x) :
    Obeys old (D.party j x).run (early D.t n ++ [none, some .three, none]) Keeps := by
  unfold Scene.party
  refine (obeys_front ho D hL hP j x _).bind fun rs F h => obeys_lift (.secrets _ _) fun ⟨mw, me⟩ => ?_
  dsimp only
  rw [← bind_pure (Front.back ..), ← List.append_nil [none, _, none]]
  refine (obeys_back ho F j x _ _ _).bind fun rs' a ha => obeys_pure ?_
  obtain ⟨r1, r2, rest, rfl, h1⟩ := h
  subst ha
  exact ⟨r1, r2, rest ++ (rs' ++ []), rfl, h1⟩
theorem obeys_newcomer (j : Party G) (ρ) : Obeys False (newcomer j ρ).run
    [none, some .one, some .four, none, none, none, none, none, none] Keeps := by
  unfold newcomer
  have d {e} {k : Steps G (Kept G)} : Deaf False e fun _ : Got G => k := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  refine obeys_call d fun r1 => obeys_call ⟨fun h => (h rfl).elim, fun _ _ _ => rfl⟩ fun r2 => ?_
  refine obeys_call ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ fun r3 => ?_
  refine obeys_call ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ fun r4 => obeys_guard ?_
  simp only [each, bind_assoc, pure_bind]
  refine obeys_call d fun _ => obeys_call d fun _ => obeys_call d fun _ => obeys_call d fun _ => obeys_call d fun _ => ?_
  exact obeys_pure ⟨_, _, _, rfl, rfl⟩
end MoulinUnaided.Engine.Witness.Enter
