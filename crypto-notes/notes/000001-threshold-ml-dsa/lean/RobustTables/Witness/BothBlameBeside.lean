import RobustTables.Witness.BothBlamePlayRun

/-! # Blame with the run on messages: the order on the set `K` passes beside cheaters that take part -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Joined
open RobustTables.Both (Fns Hid)
open RobustTables.Sworn (Keys)
open RobustTools (Committing)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Fellow
open Clerk
open RobustTables.Witness.Run (message entered blankKnown blankOffer blankGround ownEntry zeroWords own_put own_seat Alike)

/-- A call of the cheaters on the chain of a run or on the hash of tallies. -/
def look (z : J.R.Extra C) : Prog (Bytes ⊕ J.Peep C) (Two (fun _ => Out) Joint.Peep.Reply) z.Val :=
  (fun r : Option z.Val => r.getD z.law.support_nonempty.some) <$> call (R := Two (fun _ => Out) Joint.Peep.Reply) (.inr (.chain z))
/-- The view that the cheaters remember. -/
def recalled (s : Option J.R.Sight) : J.R.Sight := s.getD ⟨default, default, []⟩
variable (J C) in
/-- Cheaters that take part in runs with no fold. They follow the chain by their own calls, remember the view, and form messages, commitments and entries from the zeros that they have
named. They give a root at the lock. On all other words they act as the silent ones. -/
@[reducible] def fellow (U : Sets p.Party p.f) : J.Cheats C := ⟨Option J.R.Sight, none, fun
  | .say b none _, _ => (fun d : J.R.Dg => (fun j => some (message C U (blankGround J.R) b (zeroWords _) ⟨d, d, []⟩ j), some ⟨d, d, []⟩)) <$> look (.inl (.name (b, [])))
  | .commit b y _, s => do
    let a : J.R.Dg × J.R.Coins ← look (.inl (.step ((recalled s).said.length + 1) (recalled s).last y))
    let u : J.R.Sight := { recalled s with last := a.1, said := (recalled s).said ++ [(y, a.2)] }
    (fun c : p.Party → J.R.Dg => (fun j => some (c j), some u)) <$> each p.N fun j => look (.inr (.commit u.last j (ownEntry U b u j) 0))
  | .reveal b _ _, s => pure (fun j => some (ownEntry U b (recalled s) j, 0), s)
  | .word (.round _ (.lock _) _), s => pure (fun _ => some 0, s)
  | x, s => (fun r => (r.1, s)) <$> (mute J C).act x ()⟩

variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name} {K : Finset Name}
theorem look_serve {σ : Type} (N : J.Net σ) (z : J.R.Extra C) (T) : (look z).serve (Joint.peep N) T = (·, T) <$> Joint.chain z := by
  simp only [look, serve_map, serve_call, Joint.peep, Joint.chain, Functor.map_map]
theorem each_serve {Z Z' σ β : Type} {R : Z → Type} {R' : Z' → Type} {h : (x : Z) → σ → Prog Z' R' (R x × σ)} {s : σ} {k : ℕ} {f : Fin k → Prog Z R β} {f' : Fin k → Prog Z' R' β}
    (e : ∀ i, (f i).serve h s = (·, s) <$> f' i) : (each k f).serve h s = (·, s) <$> each k f' := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [each, serve_seq, e, ih fun i => e i.succ, bind_map_left, _root_.map_bind, serve_pure, map_pure]
/-- A round beside cheaters whose calls leave the game as it is. -/
theorem gather' {β τ : Type} (π : Run.World J.R C → p.Party → τ) {I : Run.World J.R C → Prop} {A : p.Party → τ → Prop} {B : p.Party → Option β → τ → Prop} {S : Finset p.Party}
    {f : p.Party → J.Player C (Option β)} {Z : J.Cheats C} {k c} {N : J.Net Z.σ} (hk : ∀ a v, I v → Goes U w Q key g t (· = v) (k a) fun r v' => r = (c, N) ∧ v' = v)
    (h : ∀ j ∈ S \ C, ∀ v, I v → A j (π v j) → Goes U w Q key g t (· = v) (f j) fun x v' => I v' ∧ B j x (π v' j) ∧ ∀ l ≠ j, π v' l = π v l) :
    Goes U w Q key g t (fun v => I v ∧ ∀ j ∈ S \ C, A j (π v j)) (Joint.gather Z S f k) fun r v' =>
      r.2 = N ∧ I v' ∧ (∀ j ∈ S \ C, B j (r.1 j) (π v' j)) ∧ ∀ j ∈ S ∩ C, r.1 j = c j := by
  refine Goes.fact fun v₀ k₀ => Goes.bind ((Goes.each π (I := I) (A := fun j o => j ∈ S \ C → A j o) (B := fun j x o => j ∈ S \ C → B j x o) (e := id) injective_id
    (f := fun j => if j ∈ S \ C then f j else Pure.pure none) (fun j v i a => ?_) v₀).mono (fun _ e => ⟨e, e ▸ k₀.1, fun j => e ▸ k₀.2 j⟩) fun _ _ => id) fun a => ?_
  · dsimp only [id]
    split_ifs with c
    · exact (h j c v i (a c)).mono (fun _ => id) fun _ _ e => ⟨e.1, fun _ => e.2.1, e.2.2⟩
    · exact Goes.pure fun _ e => ⟨e ▸ i, fun d => (c d).elim, fun _ _ => by rw [e]⟩
  · refine Goes.fact fun v e => Goes.bind (hk a v e.1) ?_
    rintro _
    refine Goes.fact ?_
    rintro _ ⟨rfl, rfl⟩
    refine Goes.pure fun v e' => e' ▸ ⟨rfl, e.1, fun j hj => ?_, fun j hj => if_pos hj⟩
    have : j ∉ S ∩ C := fun c => (mem_sdiff.1 hj).2 (mem_inter.1 c).2
    dsimp only
    rw [if_neg this]; exact e.2.1 j hj
/-- The hashes of one entry for each party. -/
theorem hashes (κ : J.R.Dg) (E : p.Party → J.R.Shown C) (v : Run.World J.R C) : Goes U w Q key g t (· = v) (each p.N fun l => Joint.chain (.inr (.commit κ l (E l).1 (E l).2)))
    fun d v' => (∀ l, d l = (fixedOf w g).hash (.commit κ l (E l).1 (E l).2)) ∧ v' = v :=
  (Goes.each (fun _ _ => ()) (I := (· = v)) (A := fun _ _ => True) (e := id) injective_id (B := fun l x _ => x = (fixedOf w g).hash (.commit κ l (E l).1 (E l).2))
    (fun l _ i _ => (Goes.ask (z := .inr (.commit κ l (E l).1 (E l).2)) fun _ _ _ _ c => nomatch c).mono (fun _ => id) fun _ _ c => ⟨c.2.trans i, c.1, fun _ _ => rfl⟩) v).mono
    (fun _ c => ⟨c, c, fun _ => trivial⟩) fun _ _ c => ⟨c.2.1, c.1⟩

variable {μ : J.R.Masks} {G : J.R.Ground} {N : J.Net (fellow J C U).σ} {u : J.R.Sight}
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem split' {j} (hj : j ∈ X.crew n) : j ∈ X.crew n ∩ C ∨ j ∈ X.crew n \ C := by by_cases c : j ∈ C <;> simp [hj, c]
theorem tell_say (a) : tell (fellow J C U) (.say n none a) N = (fun d : J.R.Dg => (fun j => some (message C U (blankGround J.R) n (zeroWords _) ⟨d, d, []⟩ j),
    { N with own := some ⟨d, d, []⟩ })) <$> Joint.chain (.inl (.name (n, []))) := by
  rw [Joint.tell]
  dsimp only [fellow]
  rw [serve_map, look_serve, Functor.map_map, Functor.map_map]
theorem tell_commit {u₀ : J.R.Sight} (own : N.own = some u₀) (y a) : tell (fellow J C U) (.commit n y a) N = (do
    let z : J.R.Dg × J.R.Coins ← Joint.chain (.inl (.step (u₀.said.length + 1) u₀.last y))
    let u : J.R.Sight := { u₀ with last := z.1, said := u₀.said ++ [(y, z.2)] }
    (fun c : p.Party → J.R.Dg => (fun j => some (c j), { N with own := some u })) <$> each p.N fun j => Joint.chain (.inr (.commit u.last j (ownEntry U n u j) 0))) := by
  rw [Joint.tell, own]
  dsimp only [fellow, recalled, Option.getD_some]
  rw [serve_seq, look_serve, bind_map_left, _root_.map_bind]
  refine bind_congr fun z => ?_
  dsimp only
  rw [serve_map, each_serve (β := J.R.Dg) fun j => look_serve N (.inr (.commit z.1 j (ownEntry U n ⟨u₀.name, z.1, u₀.said ++ [(y, z.2)]⟩ j) 0)) N.asked, Functor.map_map, Functor.map_map]
/-- All preparers send their true first message. -/
theorem started' (fine : X.Fine C U.1 ε) (like : Alike (blankGround J.R) G) :
    Goes U w Q key g t (fun v => Before key n μ G K v ∧ ∀ j ∈ X.crew n \ C, Run.own n v j = (none, fun _ => none, .ready))
      (Joint.gather (fellow J C U) (X.crew n) (fun j => Option.join <$> turn (.start j n [])) fun s => tell (fellow J C U) (.say n none s) N) fun r v =>
        r.2 = { N with own := some ((fixedOf w g).opening n []) } ∧ Before key n μ G K v ∧ (∀ j ∈ X.crew n, r.1 j = some (message C U G n w.1 ((fixedOf w g).opening n []) j)) ∧
          ∀ j ∈ X.crew n \ C, Run.own n v j = (some ((fixedOf w g).opening n [], .talking), fun _ => none, .ready) := by
  refine (gather' (Run.own n) (I := Before key n μ G K) (A := fun _ o => o = (none, fun _ => none, .ready))
    (c := fun j => some (message C U (blankGround J.R) n (zeroWords _) ((fixedOf w g).opening n []) j)) (N := { N with own := some ((fixedOf w g).opening n []) })
    (B := fun j x o => x = some (message C U G n w.1 ((fixedOf w g).opening n []) j) ∧ o = (some ((fixedOf w g).opening n [], .talking), fun _ => none, .ready)) ?_ ?_).mono (fun _ => id)
    fun r v e => ⟨e.1, e.2.1, fun j hj => (split' (C := C) hj).elim (fun c => (e.2.2.2 j c).trans (congrArg some (cheater_forms fine like _ _ w.2 w.2 n _ (mem_inter.1 c).2).1))
      fun c => (e.2.2.1 j c).1, fun j hj => (e.2.2.1 j hj).2⟩
  · intro a v k
    rw [tell_say]
    exact Goes.map ((Goes.ask fun _ e _ _ c => by cases c; rw [e, k.1.offers]; nofun).mono (fun _ => id) fun d _ c => ⟨by rw [c.1]; rfl, c.2⟩)
  rintro j - ⟨⟨s, T, br⟩, τ⟩ ⟨k, z⟩ o
  refine Goes.map (Goes.step ?_)
  rintro _ rfl
  refine Run.on_start (k.stands (congrArg (·.2.2) o)) ⟨congrArg (·.1) o, k.string⟩ ?_
  rw [if_pos trivial, k.ground]
  exact ⟨⟨⟨k.known, k.offers, k.ground, by simp, k.true⟩, z.first, z.done, z.broken⟩, ⟨rfl, Prod.ext (by simp [Run.own, Course.Track.put]) (congrArg (·.2) o)⟩,
    fun l hl => by simp [Run.own, Course.Track.put, hl]⟩
/-- All preparers commit to their true entries. -/
theorem committed' (fine : X.Fine C U.1 ε) (like : Alike (blankGround J.R) G) {u₀ : J.R.Sight} {y} (own : N.own = some u₀) (hu : (fixedOf w g).next {} u₀ y = u)
    (due : u₀.Takes n y) (go : ¬ ∃ x, y = .level x) (last : Course.Sight.rounds J.R n ≤ u₀.said.length + 1) :
    Goes U w Q key g t (fun v => Before key n μ G K v ∧ ∀ j ∈ X.crew n \ C, Run.own n v j = (some (u₀, .talking), fun _ => none, .ready))
      (Joint.gather (fellow J C U) (X.crew n) (fun j => (·.join.bind Sum.getRight?) <$> turn (.reply j n y)) fun s => tell (fellow J C U) (.commit n y s) N) fun r v =>
        r.2 = { N with own := some u } ∧ Before key n μ G K v ∧ ∃ σ : p.Party → Salt, (∀ j ∈ C, σ j = 0) ∧
          (∀ j ∈ X.crew n, r.1 j = some ((fixedOf w g).hash (.commit u.last j (entered C U G n w.2 u j) (σ j)))) ∧
          ∀ j ∈ X.crew n \ C, Run.own n v j = (some (u, .committed), update (fun _ => none) u.last (some (seatOf U w G n u j (σ j) none False)), .ready) := by
  refine (gather' (Run.own n) (I := Before key n μ G K) (N := { N with own := some u }) (A := fun _ o => o = (some (u₀, .talking), fun _ => none, .ready))
    (c := fun j => some ((fixedOf w g).hash (.commit u.last j (ownEntry U n u j) 0)))
    (B := fun j x o => ∃ s, x = some ((fixedOf w g).hash (.commit u.last j (entered C U G n w.2 u j) s)) ∧
      o = (some (u, .committed), update (fun _ => none) u.last (some (seatOf U w G n u j s none False)), .ready)) ?_ ?_).mono (fun _ => id) ?_
  · intro a v k
    have hs : Run.hashed {} y = y := by cases y <;> simp [Run.hashed]
    rw [tell_commit own]
    refine Goes.bind (Goes.ask fun _ _ _ _ c => nomatch c) fun z => Goes.fact ?_
    rintro _ ⟨hz, rfl⟩
    have e : ({ u₀ with last := z.1, said := u₀.said ++ [(y, z.2)] } : J.R.Sight) = u := by rw [← hu, hz, Run.Fixed.next, Run.Fixed.coins, hs]
    have e' : z.1 = u.last := congrArg (·.last) e
    dsimp only
    rw [e, e']
    exact Goes.map ((hashes u.last (fun j => (ownEntry U n u j, 0)) _).mono (fun _ => id) fun d _ c => ⟨by rw [funext c.1], c.2⟩)
  · rintro j hj ⟨⟨s, T, br⟩, τ⟩ ⟨k, z⟩ o
    refine Goes.map (Goes.step ?_)
    rintro _ rfl
    refine Run.on_last (k.stands (congrArg (·.2.2) o)) (congrArg (·.1) o) due (fun c => go c.1) last trivial hj (congrFun (congrArg (·.2.1) o) _) fun salt => ?_
    dsimp only
    rw [k.ground, hu]
    refine ⟨⟨⟨k.known, k.offers, k.ground, k.string, k.true⟩, z.first, z.done, z.broken⟩, ⟨salt, rfl, Prod.ext (by simp [Run.own, Course.Track.put]) (Prod.ext (funext fun κ => ?_)
      (congrArg (·.2.2) o))⟩, fun l hl => (own_seat hl).trans (own_put hl)⟩
    by_cases c : κ = u.last
    · subst c; simp [Run.own, Committing.State.put]; rfl
    · simpa [Run.own, Committing.State.put, c] using congrArg (·.2.1 κ) o
  · rintro r v ⟨e, k, sat, told⟩
    choose! σ hσ sat using sat
    refine ⟨e, k, fun j => if j ∈ C then 0 else σ j, fun j hj => if_pos hj, fun j hj => ?_, fun j hj => by dsimp only; rw [if_neg (mem_sdiff.1 hj).2]; exact sat j hj⟩
    dsimp only
    rcases split' (C := C) hj with c | c
    · rw [if_pos (mem_inter.1 c).2, told j c, show ownEntry U n u j = entered C U G n w.2 u j from (cheater_forms fine like w.1 w.1 _ _ n u (mem_inter.1 c).2).2]
    · rw [if_neg (mem_sdiff.1 c).2]; exact hσ j c
variable {σ : p.Party → Salt}
/-- All preparers reveal, and each reveal opens its commitment. -/
theorem revealed' (fine : X.Fine C U.1 ε) (like : Alike (blankGround J.R) G) (own : N.own = some u) (zero : ∀ j ∈ C, σ j = 0) {said} {h : p.Party → J.R.Dg}
    (hh : ∀ j ∈ X.crew n, h j = (fixedOf w g).hash (.commit u.last j (entered C U G n w.2 u j) (σ j))) :
    Goes U w Q key g t (fun v => Before key n μ G K v ∧ ∀ j ∈ X.crew n \ C,
        Run.own n v j = (some (u, .committed), update (fun _ => none) u.last (some (seatOf U w G n u j (σ j) none False)), .ready))
      (reveals (fellow J C U) n u said h N) fun r v => ∃ E ρ, r = (.inr ⟨u, said, E⟩, N) ∧ (∀ j ∈ X.crew n, E j = (entered C U G n w.2 u j, σ j)) ∧
        ρ = (fixedOf w g).hash (.root u.last fun l => if l ∈ X.crew n then some ((fixedOf w g).hash (.commit u.last l (E l).1 (E l).2)) else none) ∧
        Before key n μ G K v ∧ ∀ j ∈ X.crew n \ C, (Run.own n v j).1 = some (u, .committed) ∧
          (∃ full, (Run.own n v j).2.1 u.last = some (seatOf U w G n u j (σ j) (some ρ) full)) ∧ (Run.own n v j).2.2 = .ready := by
  refine Goes.bind (Goes.ask fun _ _ => nofun) fun ρ => Goes.fact fun v₀ e₀ => Goes.bind ((Goes.gather (Run.own n) (I := Before key n μ G K) (N := N)
    (c := fun j => some (ownEntry U n (recalled N.own) j, 0))
    (A := fun j o => o = (some (u, .committed), update (fun _ => none) u.last (some (seatOf U w G n u j (σ j) none False)), .ready))
    (B := fun j x o => x = some (entered C U G n w.2 u j, σ j) ∧ o.1 = some (u, .committed) ∧ (∃ full, o.2.1 u.last = some (seatOf U w G n u j (σ j) (some ρ) full)) ∧ o.2.2 = .ready)
    (fun _ => rfl) ?_).mono (fun v e => ⟨e ▸ e₀.2.1, fun j hj => e ▸ e₀.2.2 j hj⟩) fun _ _ => id) ?_
  · rintro j - ⟨⟨s, T, br⟩, τ⟩ ⟨k, z⟩ o
    refine Goes.map (Goes.step ?_)
    rintro _ rfl
    have seat := congrArg (·.2.1 u.last) o
    simp only [update_self] at seat
    refine Run.on_root (k.stands (congrArg (·.2.2) o)) (congrArg (·.1) o) seat ⟨rfl, id⟩ ?_
    refine ⟨⟨⟨k.known, k.offers, k.ground, k.string, k.true⟩, z.first, z.done, z.broken⟩, ⟨rfl, congrArg (·.1) o, ⟨τ.Others u.last (X.crew n) j, ?_⟩, congrArg (·.2.2) o⟩,
      fun l hl => own_seat hl⟩
    simp [Run.own, Committing.State.put]
  rintro ⟨a, M⟩
  refine Goes.fact fun v ⟨m, k, got, told⟩ => ?_
  obtain rfl : M = N := m
  have all (j) (hj : j ∈ X.crew n) : a j = some (entered C U G n w.2 u j, σ j) := by
    rcases split' (C := C) hj with c | c
    · rw [show a j = _ from told j c, own, zero j (mem_inter.1 c).2]
      exact congrArg (fun x => some (x, (0 : Salt))) (cheater_forms fine like w.1 w.1 _ _ n u (mem_inter.1 c).2).2
    · exact (got j c).1
  have hE (j) (hj : j ∈ X.crew n) : (a j).getD default = (entered C U G n w.2 u j, σ j) := by rw [all j hj]; rfl
  dsimp only
  rw [if_neg fun ⟨j, hj, c⟩ => Option.some_ne_none _ ((all j hj).symm.trans c)]
  refine Goes.bind (hashes u.last (fun j => (a j).getD default) v) fun d => Goes.pure fun v' c => ⟨fun j => (a j).getD default, ρ, ?_, hE, ?_, c.2 ▸ k, fun j hj => c.2 ▸ (got j hj).2⟩
  · exact congrArg (·, M) (if_neg fun ⟨l, hl, ne⟩ => ne ((c.1 l).trans (by rw [hE l hl, hh l hl])))
  · refine e₀.1.trans (congrArg (fun x => (fixedOf w g).hash (.root u.last x)) (funext fun l => ?_))
    split_ifs with hl
    exacts [by dsimp only; rw [hE l hl, hh l hl], rfl]
/-- The list passes at all honest preparers. -/
theorem closed' (sub : K ⊆ (X.attempts n).toFinset) (named : u.first.2 = K) (true' : ∀ x ∈ X.attempts n, u.first.1 x = Run.trueReply G.under x)
    (zero : ∑ j ∈ X.crew n, entered C U G n w.2 u j () = 0) {said} {E : p.Party → J.R.Shown C} (hE : ∀ j ∈ X.crew n, E j = (entered C U G n w.2 u j, σ j)) {ρ : J.R.Dg}
    (top : ρ = (fixedOf w g).hash (.root u.last fun l => if l ∈ X.crew n then some ((fixedOf w g).hash (.commit u.last l (E l).1 (E l).2)) else none)) :
    Goes U w Q key g t (fun v => Before key n μ G K v ∧ ∀ j ∈ X.crew n \ C, (Run.own n v j).1 = some (u, .committed) ∧
        (∃ full, (Run.own n v j).2.1 u.last = some (seatOf U w G n u j (σ j) (some ρ) full)) ∧ (Run.own n v j).2.2 = .ready)
      (closing (fellow J C U) n ⟨u, said, E⟩ N) fun r v => r = (none, N) ∧ Run.Passed n (fun _ => K) (X.crew n \ C) v := by
  have sum : ∑ l ∈ X.crew n, (E l).1 () = 0 := (sum_congr rfl fun l hl => by rw [hE l hl]).trans zero
  let I (l : List p.Party) (v : Run.World J.R C) : Prop := (l.Nodup ∧ ∀ j ∈ l, j ∈ X.crew n \ C) ∧ Run.Kept key n μ G v ∧ Run.Passed n (fun _ => K) ((X.crew n \ C) \ l.toFinset) v ∧
    ∀ j ∈ l, (Run.own n v j).1 = some (u, .committed) ∧ (∃ full, (Run.own n v j).2.1 u.last = some (seatOf U w G n u j (σ j) (some ρ) full)) ∧ (Run.own n v j).2.2 = .ready
  unfold closing
  simp only [if_pos sum]
  refine Goes.bind ((Goes.forM (I := I) (fun j l => Goes.map (Goes.step ?_)) _).mono
    (fun v e => ⟨⟨nodup_toList _, fun _ => mem_toList.1⟩, e.1.1, by simpa using e.1.2, fun j hj => e.2 j (mem_toList.1 hj)⟩) fun _ _ => id)
    fun _ => Goes.pure fun v e => ⟨rfl, by simpa using e.2.2.1⟩
  rintro ⟨⟨s, T, br⟩, τ⟩ ⟨⟨nd, mem⟩, k, z, o⟩
  obtain ⟨run, ⟨full, seat⟩, ready⟩ := o j List.mem_cons_self
  have hj := mem j List.mem_cons_self
  obtain ⟨new, nd⟩ := List.nodup_cons.1 nd
  refine Run.on_list (k.stands ready) run seat rfl ⟨id, id⟩ (hE j (mem_sdiff.1 hj).1) top sum ?_
  simp only [Run.closing, named]
  have e : (X.crew n \ C) \ l.toFinset = insert j ((X.crew n \ C) \ (j :: l).toFinset) := by
    generalize X.crew n \ C = S at hj
    ext x; by_cases c : x = j <;> simp [c, hj, new]
  refine ⟨⟨nd, fun x hx => mem x (List.mem_cons_of_mem _ hx)⟩, ⟨k.known, k.offers, Eq.trans ?_ k.ground, k.string, k.true⟩, e ▸ z.step (by simp) ready sub ?_, fun l hl => ?_⟩
  · simp only [Run.groundOf, Front.at', (Run.note_pass ..).1]
  · rw [Course.Breaks, named]
    exact or_iff_right fun ⟨a, ha, ne⟩ => ne ((true' a ha).trans (k.true a ha).symm)
  · have ne : l ≠ j := fun c => new (c ▸ hl)
    rw [(own_seat ne).trans ((own_put ne).trans (by simp only [Run.own, (Run.note_pass s.1 j n K).2 l ne] : _ = Run.own n ((s, T, br), τ) l))]
    exact o l (List.mem_cons_of_mem _ hl)
/-- From the start to the end of the order. -/
theorem beside_opens (fine : X.Fine C U.1 ε) (ok : J.R.Ok) (like : Alike (blankGround J.R) G) (flat : J.R.blocks n = none) (sub : K ⊆ (X.attempts n).toFinset) :
    Goes U w Q key g t (fun v => Before key n μ G K v ∧ ∀ j ∈ X.crew n \ C, Run.own n v j = (none, fun _ => none, .ready))
      (Joint.opening (fellow J C U) n K [] N >>= fun r => r.1.elim (fun e => pure (ending e r.2)) fun y => closing (fellow J C U) n y r.2) fun r v =>
        (∃ s, r = (none, { N with own := s })) ∧ Run.Passed n (fun _ => K) (X.crew n \ C) v := by
  rw [Joint.opening, onward, LawfulMonad.bind_assoc]
  refine Goes.bind (started' fine like) ?_
  rintro ⟨a, M⟩
  refine Goes.fact fun v ⟨m, k, all, got⟩ => ?_
  obtain rfl : M = _ := m
  dsimp only
  rw [if_neg fun ⟨j, hj, c⟩ => Option.some_ne_none _ ((all j hj).symm.trans c), LawfulMonad.bind_assoc]
  refine Goes.bind (Goes.ask fun _ e _ _ c => by cases c; rw [e, k.1.offers]; nofun) fun d => Goes.fact ?_
  rintro _ ⟨hd, rfl⟩
  have o : (fixedOf w g).opening n [] = ⟨d, d, []⟩ := by rw [hd]; rfl
  rw [o] at all got ⊢
  rw [show Course.Sight.rounds J.R n - 1 = 0 by simp [Course.Sight.rounds, flat], talks, LawfulMonad.bind_assoc]
  refine Goes.bind (Goes.ask fun _ _ _ _ c => nomatch c) fun z => Goes.fact ?_
  rintro _ ⟨hz, rfl⟩
  obtain ⟨due, go, named, true', zero⟩ := flat_passes fine ok flat sub (m := fun j => (a j).getD default) (fun j hj => by rw [show a j = _ from all j hj]; rfl) z
  dsimp only at hz ⊢
  generalize replyTo n K ⟨d, d, []⟩ (fun j => (a j).getD default) = y at hz due go named true' zero ⊢
  have hu : (fixedOf w g).next {} ⟨d, d, []⟩ y = ⟨d, z.1, [] ++ [(y, z.2)]⟩ := by
    have e : Run.hashed {} y = y := by cases y <;> simp [Run.hashed]
    rw [hz, Run.Fixed.next, Run.Fixed.coins, e]
  generalize (⟨d, z.1, [] ++ [(y, z.2)]⟩ : J.R.Sight) = u at hu named true' zero ⊢
  rw [onward, LawfulMonad.bind_assoc]
  refine Goes.bind ((committed' fine like rfl hu due go (by simp [Course.Sight.rounds, flat])).mono (fun _ e => by rw [e]; exact ⟨k, got⟩) fun _ _ => id) ?_
  rintro ⟨c, M⟩
  refine Goes.fact fun v ⟨e, k, σ, none', hσ, sat⟩ => ?_
  obtain rfl : M = _ := e
  dsimp only
  rw [if_neg fun ⟨j, hj, e⟩ => Option.some_ne_none _ ((hσ j hj).symm.trans e)]
  refine Goes.bind ((revealed' (K := K) (μ := μ) (G := G) (u := u) (σ := σ) fine like rfl none' fun j hj => by rw [show c j = _ from hσ j hj]; rfl).mono
    (pre' := (· = v)) (fun _ e => by rw [e]; exact ⟨k, sat⟩) fun _ _ => id) ?_
  rintro _
  refine Goes.fact ?_
  rintro v ⟨E, ρ, rfl, hE, top, k, o⟩
  exact (closed' sub named true' (zero w.2) hE top).mono (pre' := (· = v)) (fun _ e => by rw [e]; exact ⟨k, o⟩) fun _ _ e => ⟨⟨_, e.1⟩, e.2⟩
/-- With no fold the check passes beside these cheaters. -/
theorem beside_goes (fine : X.Fine C U.1 ε) (ok : J.R.Ok) (flat : J.R.blocks n = none) (sub : K ⊆ (X.attempts n).toFinset) :
    Goes U w Q key g t (Run.Prepared key n μ) (Joint.run (fellow J C U) n K N) fun r v =>
      (∃ s, r = (none, { N with begun := insert n N.begun, own := s })) ∧ Run.Passed n (fun _ => K) (X.crew n \ C) v := by
  refine Goes.fact fun v₀ h => Goes.bind (c := pure _) (Goes.pure (post := fun r v => r = ((blankOffer J.R, []), N) ∧ v = v₀) fun _ e => ⟨rfl, e⟩) ?_
  rintro _
  refine Goes.fact ?_
  rintro v₁ ⟨rfl, rfl⟩
  refine Goes.bind (offered fun v e => by rw [e, h.track]; simp) fun _ => ?_
  exact (beside_opens (N := { N with begun := insert n N.begun }) (μ := μ) (G := Run.groundOf key v₁.1.1 (blankKnown J.R) (blankOffer J.R, μ)) fine ok
    ⟨rfl, rfl, fun a => (h.zero a).1.symm, fun a => (h.zero a).2.symm⟩ flat sub).mono (fun v e => by rw [e]; exact before_of (K := K) h) fun _ _ => id
end Fellow
open Clerk Fellow
variable {U : Sets p.Party p.f} {key : Key} {ε : ℝ} {n : Name} {K : Finset Name}

/-- **The order on the set `K` brings the run to a pass beside cheaters.** Take a batch with no fold, which all holders prepare, any corrupt set inside the `f` named holders and a set `K` of
attempts. A script brings the honest preparers to *ready* and makes the offer. The cheaters follow the chain by their own calls and send what their named zeros give. The order then
reports no event and notes nobody, and all honest preparers have passed with `K` in a run that is not broken. -/
theorem settle_passes_beside (fine : X.Fine C U.1 ε) (ok : J.R.Ok) (hk : KeyTest key.2) (flat : J.R.blocks n = none) (sub : K ⊆ (X.attempts n).toFinset)
    (w : Hid J C) (Q : ℕ) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y) :
    ∀ y ∈ (Joined.run U w Q key g t (lifted (Run.prepare n) >>= fun _ => network (fellow J C U) (.inr (.settle n (some K))) { own := none }) (State.first J C) b).support,
      let F := y.1.2.1.1.1.1; y.1.1.1 = none ∧ y.1.1.2.off = ∅ ∧ ¬ y.1.1.2.stalled ∧ ¬ y.1.2.1.1.2.2 ∧ F.chosen n = some K ∧ ∀ j ∈ X.crew n \ C, F.stage j n = .passed := fun y hy => by
  obtain ⟨⟨s, a⟩, h⟩ := from_start fine hk (fun μ => beside_goes (μ := μ) (N := { own := none }) fine ok flat sub) b y hy
  obtain ⟨j₀, h₀⟩ := card_pos.1 (show 0 < #(X.crew n \ C) by
    have := Passes.wide fine.ok U.2 (b := n); have := le_card_sdiff C (X.crew n); have := card_le_card fine.sub; have := fine.card; omega)
  obtain ⟨K₁, e⟩ := Option.ne_none_iff_exists'.1 (h.done j₀ h₀).1
  obtain ⟨_, -, rfl⟩ := h.first K₁ e
  exact ⟨congrArg (·.1) a, congrArg (·.2.off) a, fun c => (congrArg (·.2.stalled) a).mp c, fun c => (h.broken.1 c).elim fun _ x => x.2 e, e, fun j hj => (h.done j hj).2 e⟩

end RobustTables.Witness
