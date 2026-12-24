import Rime.BoundSessions.Proof.Sessions.ShareBoxRun
import Rime.BoundSessions.Proof.Sessions.ShareBoxSignLeft
noncomputable section
namespace Rime.BoundSessions.Share.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W)) (g : Table ρ W) (j : Bytes → Out) (J : Job ρ W)
  (t : BS ρ W) (b : Sums.Content ρ W) (e : Entry ρ W)
def Job.marked (u : Coins ρ) : Sums.Content ρ W := { b with flags := update b.flags J.i (some (J.flag u)), spoilt := b.picks.isNone }
def Job.sum (u : Coins ρ) (k : Fin ρ.K) : Option (Vec 5 Fq) :=
  if b.picks.isSome ∧ (J.marked b u).Released k then ((J.p k).map (·.c)).map fun ch => ∑ h ∈ b.honest, bare t b k ch h else none
def Job.other (u : Coins ρ) (k : Fin ρ.K) : PMF (Option (Vec 5 Fq)) :=
  if J.flag u k then ((J.sum t b u k).elim (unif _) fun s =>
    .pure (s + J.out g k + ∑ h ∈ J.rest, ((e.sent k h).2 - (e.sent k h).1))).map some else .pure none
def Job.noted (z : Fin ρ.K → Option (Vec 5 Fq)) : Entry ρ W :=
  { e with sent := fun k => update (e.sent k) J.i (((z k).map (·, J.out g k)).getD 0) }
variable {t b}
theorem box_sign {n : ℕ} {c : Fin ρ.K → Option Out} (hb : t.contents[n]? = some b) (hx : b.x J.i = some J.x)
    (hE : t.shares J.i = some J.E) (hf : b.flags J.i = none) (hS : b.S = J.c.S)
    (hc : ∀ k, b.picks.elim (((c k).map sampleInBall).filter admissible) (fun p => (p k).map (·.c)) = (J.p k).map (·.c)) :
    run C' g j (box (.sign n J.i c)) t = (unif (Coins ρ)).map fun u =>
      (some fun k => (b.picks.bind (· k), J.flag u k, J.sum t b u k), { t with contents := t.contents.set n (J.marked b u) }) := by
  rw [run_box]
  simp only [Sums.answer, hb, hx, hE, hf, hc, hS]
  refine congrArg _ (funext fun u => ?_)
  simp only [Job.sum, Job.marked, bare, Sums.Content.honest, hS]
  rfl
theorem run_parts (u : Coins ρ) (t' : BS ρ W) : run C' g j (each ρ.K fun k => if J.flag u k then do
      let out := outer J.i J.key J.c.S (← side (.s (.mask J.X k)))
      (fun z => some (z, out)) <$> (J.sum t b u k).elim (sample (unif _)) fun sum =>
        pure (sum + out + ∑ h ∈ (J.c.S.1 \ W.C).erase J.i, ((e.sent k h).2 - (e.sent k h).1))
    else pure none) t' = (each ρ.K (J.other g t b e u)).map fun z => (fun k => (z k).map (·, J.out g k), t') := by
  refine run_each (φ := fun k (z : Option (Vec 5 Fq)) => z.map (·, J.out g k)) fun k => ?_
  unfold Job.other
  split_ifs
  · rw [run_bind, run_side, PMF.pure_bind, run_map, PMF.map_comp]
    cases J.sum t b u k with
    | none => simp only [Option.elim, run_sample, PMF.map_comp]; rfl
    | some s => simp only [Option.elim, run_pure, PMF.pure_map]; rfl
  · rw [PMF.pure_map]; rfl
theorem right_tail (off : Option Dig) (s : Above ρ W) {n : ℕ} (hb : t.contents[n]? = some b) (hx : b.x J.i = some J.x)
    (hE : t.shares J.i = some J.E) (hf : b.flags J.i = none) (hS : b.S = J.c.S) (hp : ∀ p ∈ b.picks, p = J.p)
    (spec : ∀ k, ∀ x ∈ J.p k, x.c = sampleInBall (g.f x.ctilde) ∧ admissible x.c = true) :
    ((run C' g j (box (.sign n J.i fun k => (J.p k).map fun x => g.f x.ctilde)) t).bind fun y =>
        run C' g j (y.1.elim (pure (((none : Option (Fin ρ.K → Option (Vec 5 Fq))), (⟨off, none⟩ : Link ρ W),
            ([] : List (Note (Gs ρ W)))), s)) fun r => do
          let z ← each ρ.K fun k => if (r k).2.1 then do
              let out := outer J.i J.key J.c.S (← side (.s (.mask J.X k)))
              (fun z => some (z, out)) <$> (r k).2.2.elim (sample (unif _)) fun sum =>
                pure (sum + out + ∑ h ∈ (J.c.S.1 \ W.C).erase J.i, ((e.sent k h).2 - (e.sent k h).1))
            else pure none
          pure ((some fun k => (z k).map (·.1), ⟨off, none⟩, [.answer J.c.ssid (given J.p fun k => (z k).map (·.1))]),
            { s with entries := s.entries.set n { e with sent := fun k => update (e.sent k) J.i ((z k).getD 0) } })) y.2) =
    (unif (Coins ρ)).bind fun y => (each ρ.K (J.other g t b e y)).map fun z =>
      (((some z, ⟨off, none⟩, [.answer J.c.ssid (given J.p z)]), { s with entries := s.entries.set n (J.noted g e z) }),
        { t with contents := t.contents.set n (J.marked b y) }) := by
  have hc (k) : b.picks.elim ((((J.p k).map fun x => g.f x.ctilde).map sampleInBall).filter admissible) (fun p => (p k).map (·.c)) =
      (J.p k).map (·.c) := by
    cases q : b.picks with
    | some p => rw [hp p q]; rfl
    | none =>
      cases r : J.p k with
      | none => rfl
      | some x =>
        have := spec k x r
        simp [Option.filter, ← this.1, this.2]
  rw [box_sign C' g j J hb hx hE hf hS hc, PMF.bind_map]
  refine congrArg _ (funext fun y => ?_)
  simp only [comp_apply, Option.elim_some]
  rw [run_bind, run_parts C' g j J e y, PMF.bind_map]
  refine congrArg _ (funext fun z => ?_)
  have m : (fun k => ((z k).map (·, J.out g k)).map (·.1)) = z := funext fun k => by cases z k <;> rfl
  simp only [comp_apply, run_pure, m]
  rfl
variable (G : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (key : Fin ρ.n → Key) (room : Room)
  (u : Dig) (sd : Fin ρ.n → Seed) (off : Option Dig) (a a' : Tok ρ) (c : Masked.Session ρ W) (K : Kept ρ W) (s : Above ρ W)
theorem right_start (hs : s.cells = K.cells) :
    run C' g j (request G i key s room (.sign u sd) ⟨off, some ((u, a'), some c)⟩) t =
    if Passes g G sd c K ∧ ∃ k, (picksOf g G sd c K k).isSome then
      let J := jobOf g G i E key sd a c K; let n := s.find c.ssid; let e := s.entries.getD n ⟨c.ssid, 0, 0⟩
      (run C' g j (box (.sign n i fun k => (J.p k).map fun x => g.f x.ctilde)) t).bind fun y =>
        run C' g j (y.1.elim (pure ((none, ⟨off, none⟩, []), s)) fun r => do
          let z ← each ρ.K fun k => if (r k).2.1 then do
              let out := outer i key c.S (← side (.s (.mask J.X k)))
              (fun z => some (z, out)) <$> (r k).2.2.elim (sample (unif _)) fun sum =>
                pure (sum + out + ∑ h ∈ (c.S.1 \ W.C).erase i, ((e.sent k h).2 - (e.sent k h).1))
            else pure none
          pure ((some fun k => (z k).map (·.1), ⟨off, none⟩, [.answer c.ssid (given J.p fun k => (z k).map (·.1))]),
            { s with entries := s.entries.set n { e with sent := fun k => update (e.sent k) i ((z k).getD 0) } })) y.2
    else .pure (((none, ⟨off, none⟩, []), s), t) := by
  have st (p : Fin ρ.K → Option Pick) : run C' g j (each ρ.K fun k => (p k).elim (pure none) fun x => some <$> fips x.ctilde) t =
      .pure (fun k => (p k).map fun x => g.f x.ctilde, t) := Quantum.lawWith_each fun k => by
    cases p k with
    | none => rfl
    | some x => exact (run_map ..).trans (by rw [run_fips, PMF.pure_map]; rfl)
  simp only [request, if_true]
  rw [run_bind, run_pads, PMF.pure_bind, hs]
  dsimp only
  by_cases h : Passes g G sd c K
  · rw [if_pos h, run_bind, run_picks, PMF.pure_bind]
    dsimp only
    by_cases h' : ∃ k, (picksOf g G sd c K k).isSome
    · rw [if_pos h', if_pos ⟨h, h'⟩, run_bind, run_side, PMF.pure_bind, run_bind, st, PMF.pure_bind, run_bind]
      unfold jobOf picksOf
      generalize picksAt g.f G c _ = p
      rfl
    · rw [if_neg h', if_neg fun x => h' x.2]; rfl
  · rw [if_neg h, if_neg fun x => h x.1]; rfl
theorem jobOf_p : (jobOf g G i E key sd a c K).p = picksOf g G sd c K := by simp only [jobOf]
theorem right_sign (hs : s.cells = K.cells) (h : Passes g G sd c K ∧ ∃ k, (picksOf g G sd c K k).isSome)
    (he : s.entries[s.find c.ssid]? = some e) (hb : t.contents[s.find c.ssid]? = some b) (hx : b.x i = some a.x)
    (hE : t.shares i = some E) (hf : b.flags i = none) (hS : b.S = c.S) (hp : ∀ p ∈ b.picks, p = picksOf g G sd c K) :
    let J := jobOf g G i E key sd a c K
    run C' g j (request G i key s room (.sign u sd) ⟨off, some ((u, a'), some c)⟩) t = (unif (Coins ρ)).bind fun y =>
      (each ρ.K (J.other g t b e y)).map fun z => (((some z, ⟨off, none⟩, [.answer c.ssid (given J.p z)]),
        { s with entries := s.entries.set (s.find c.ssid) (J.noted g e z) }),
        { t with contents := t.contents.set (s.find c.ssid) (J.marked b y) }) := by
  intro J
  have ge : s.entries.getD (s.find c.ssid) ⟨c.ssid, 0, 0⟩ = e := by rw [List.getD_eq_getElem?_getD, he]; rfl
  rw [right_start C' g j G i E key room u sd off a a' c K s hs, if_pos h]
  dsimp only
  rw [ge]
  refine right_tail C' g j J e off s hb hx hE hf hS (fun p q => (hp p q).trans (jobOf_p ..).symm) fun k x r => ?_
  rw [jobOf_p] at r
  have := steerAt_spec (Option.mem_def.1 r)
  exact ⟨this.1, this.2.1⟩
end Rime.BoundSessions.Share.Box
