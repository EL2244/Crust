import Ogive.Proof.Three.RowsCalls
import Ogive.Proof.Three.RowsLinear
/-! # The law of a Score on a fixed table, from the law of its tables -/
noncomputable section
namespace Ogive.Three.Proof.RowsStep
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α : Type}
abbrev Vals (Γ : Setting) := (z : Ora .three Γ) → z.Ans
section
variable (G Gp : Vals Γ) (A : Mat) (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (P : Pool Γ) (pid : Hash) (r : Γ.Party → Pair) (x₀ : Option Pair) (t : Vec 6 Fq) (d₁ : Hash)
  (l : Listed (Ask .three Γ)) (rq : Request Γ)
/-- The Claim at the start of a Score. -/
def claimed₀ (d₂ : Hash) : Three.Code Γ (Option (Told Γ) × Hash) := match rq, (β.stages (i, d₁)).getLast?, (e.digs (i, d₁)).getLast? with
  | .later _ _ told, some y, some z => do let c ← toldOf P pid y.st told 0 y.st.places.length; pure (some c, ← H (.claim z.d c.1 y.st.places.length 0 c.2))
  | _, _, _ => pure (none, d₂)
def stageAt (d : Hash) (n k : ℕ) (c : List Bytes) : Hash := G (pt (.stage d n k c))
def askedAt (pb : Hash) : Hash := G (pt (.asked pb rq))
def begun := Hop.eval G (begin d₁ (β.stages (i, d₁)).getLast? rq)
/-- The record of the digest. -/
def digOf : Dig Γ :=
  let a := begun G β i d₁ rq; let places := Hop.eval Gp (picks A t d₁ l a.1 a.2.2.1 rq.sizes.1); let c := Hop.eval G (claimed₀ β e i P l.pid d₁ rq a.2.1)
  ⟨a.1, c.1, rq.sizes.1, rq.sizes.2, places, stageAt G c.2 rq.sizes.1 rq.sizes.2 (places.map (·.2.2.ctilde))⟩
variable (z : Dig Γ)
def ownO := Hop.eval G (own P.p (realO A P pid r x₀ z.kit z.places))
def record (T : Tables Γ) : Scored Γ :=
  let a := begun G β i d₁ rq; ⟨rq, askedAt G rq a.2.2.2, a.2.1, a.1, a.2.2.1 + z.n, ⟨z.places, z.kit, ownO G A P l.pid r x₀ z⟩, T⟩
/-- Reply, books and notes after a Score with the tables T. -/
def ending (T : Tables Γ) : Both Γ (List ℕ × Counts Γ × Counts Γ × Tables Γ) :=
  let d₂ := (begun G β i d₁ rq).2.1
  ((z.places.map (·.1), ownO G A P l.pid r x₀ z P.p + Hop.eval G (veils l.pid P d₂ z.places z.kit P.p), Hop.eval G (veils l.pid P d₂ z.places z.kit (P.p + 2)), T),
    { β with stages := update β.stages (i, d₁) (β.stages (i, d₁) ++ [record G A β i P r x₀ d₁ l rq z T]) },
    { e with digs := update e.digs (i, d₁) (e.digs (i, d₁) ++ [z]), kits := update e.kits (i, l.pid) (z.kit + z.places.length) })
/-- All other honest parties hold the digest. -/
abbrev IsLast : Prop := ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (e.digs (P.S q, d₁))[(β.stages (i, d₁)).length]?.map (·.d) = some z.d
def closing (T : Tables Γ) : Three.Code Γ (Tables Γ) := do
  let o ← each 3 (realO A P pid r x₀ z.kit z.places)
  let b ← each 3 fun g => staged z.places fun m _ => piece pid P.S P.more.named (z.kit + m) g
  let all ← others β P pid d₁ (β.stages (i, d₁)).length z.d ⟨z.places, z.kit, o⟩ T
  pure (mend z.places.length (firstBit z.places.length fun m => ∑ g, b g m (∑ g, o g m + Γ.ρ.lo)) (∑ q, share q o (all q)) T)
def realTables (o : Fin 3 → Counts Γ) : Three.Code Γ (Tables Γ) := do
  pure (tables z.places.length P.p o (← pieces pid P ⟨z.places, z.kit, o⟩) (← own P.p fun g => stream pid P.S g (.stage z.d)))
/-- The law of the tables. -/
def tablesLaw (uniform : Bool) : PMF (Tables Γ) :=
  if uniform then (unif (Tables Γ)).map fun x =>
    if IsLast β e i P d₁ z then Hop.eval G (closing A β i P pid r x₀ d₁ z (cut z.places.length x)) else cut z.places.length x
  else .pure (Hop.eval G (realTables P pid z (ownO G A P pid r x₀ z)))
variable {U : Ora .three Γ → Prop} {A β e i P pid r x₀ d₁ rq z}
theorem only_claimed₀ {d₂} (h : Kitted U pid) (h' : ∀ d o n c p, U (pt (.claim d o n c p))) : Only U (claimed₀ β e i P pid d₁ rq d₂) := by
  unfold claimed₀; split
  exacts [only_bind (only_toldOf h) fun _ => only_bind (only_H (h' ..)) fun _ => trivial, trivial]
theorem un_realO {kit places c} : Only Unstaged (realO A P pid r x₀ kit places c) := only_realO (fun _ _ => trivial) fun _ _ => ⟨un_nonce, un_noise⟩
theorem only_bits (h : Kitted U pid) {kit} {places : List (ℕ × Attempt × Pick)} {c} : Only U (staged places fun m _ => piece pid P.S P.more.named (kit + m) c) :=
  only_staged fun _ _ _ => only_piece (fun _ => ⟨(h _).1, fun g => ((h _).2 g).1⟩) fun g => ((h _).2 g).2
theorem un_others {k d st T} : Only Unstaged (others β P pid d₁ k d st T) := only_each fun _ => only_ite (fun e => only_bind (only_pieces un_kits) fun _ =>
  only_bind (only_own fun _ e' => only_stream (un_stage (known_own e e'))) fun _ => trivial) fun _ => trivial
theorem un_closing {T} : Only Unstaged (closing A β i P pid r x₀ d₁ z T) :=
  only_bind (only_each fun _ => un_realO) fun _ => only_bind (only_each fun _ => only_bits un_kits) fun _ => only_bind un_others fun _ => trivial
theorem noDraw_realTables {o} : NoDraw (realTables P pid z o) := Only.noDraw (U := fun _ => True) <|
  only_bind (only_pieces fun _ => ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩) fun _ => only_bind (only_own fun _ _ => only_stream ⟨trivial, fun _ => trivial⟩) fun _ => trivial
end
variable (g : Table Γ) (w : Written Γ) {A : Mat} {β : Books Γ} {e : Extra Γ} {i : Γ.Party} {P : Pool Γ} {r : Γ.Party → Pair} {x₀ : Option Pair} {t : Vec 6 Fq} {d₁ : Hash}
  {l : Listed (Ask .three Γ)} {rq : Request Γ}
/-- The part of a Score after the digest. -/
def rest (v : Way) (A : Mat) (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (P : Pool Γ) (pid : Hash) (r : Γ.Party → Pair) (x₀ : Option Pair) (d₁ : Hash)
    (noted : (Fin 3 → Counts Γ) → Tables Γ → Books Γ) (z : Dig Γ) : C Γ (Option ((Fin 3 → Counts Γ) × Tables Γ × Books Γ × Extra Γ)) :=
  if SameStage e i d₁ z then do
    let o ← run (own P.p (realO A P pid r x₀ z.kit z.places))
    let T ← if v.tables then do
        let T := cut z.places.length (← sample (unif (Tables Γ)))
        if IsLast β e i P d₁ z then run (closing A β i P pid r x₀ d₁ z T) else pure T
      else run (realTables P pid z o)
    pure (some (o, T, noted o T, { e with digs := update e.digs (i, d₁) (e.digs (i, d₁) ++ [z]) }))
  else pure none
theorem scoreByDigest_eq {v : Way} {pid coin d₂ places noted} : scoreByDigest v A β e i P pid r x₀ d₁ rq coin d₂ places noted =
    run (claimed₀ β e i P pid d₁ rq d₂) >>= fun c => run (H (.stage c.2 rq.sizes.1 rq.sizes.2 (places.map (·.2.2.ctilde)))) >>= fun d =>
      rest v A β e i P pid r x₀ d₁ noted ⟨coin, c.1, rq.sizes.1, rq.sizes.2, places, d⟩ := by
  unfold scoreByDigest claimed₀
  cases rq <;> cases (β.stages (i, d₁)).getLast? <;> cases (e.digs (i, d₁)).getLast? <;> rfl
theorem onG_rest {v : Way} {pid noted z} : onG .late A g w (rest v A β e i P pid r x₀ d₁ noted z) =
    if SameStage e i d₁ z then (tablesLaw (seen .late A g w) A β e i P pid r x₀ d₁ z v.tables).map fun T => (some (ownO (seen .late A g w) A P pid r x₀ z, T,
      noted (ownO (seen .late A g w) A P pid r x₀ z) T, { e with digs := update e.digs (i, d₁) (e.digs (i, d₁) ++ [z]) }), w) else .pure (none, w) := by
  rw [rest, onG_ite]
  refine if_congr Iff.rfl ?_ rfl
  rw [onG_bind, onG_run _ _ _ _ (only_own (U := Unstaged) fun _ _ => un_realO).noDraw, PMF.pure_bind, tablesLaw, onG_ite]
  refine (if_congr Iff.rfl ?_ ?_).trans (apply_ite (PMF.map _) ..).symm
  · rw [onG_bind, onG_sample, PMF.bind_map, PMF.map_comp, PMF.map]
    refine congrArg _ (funext fun x => ?_)
    simp only [comp, onG_ite, onG_bind, onG_run _ _ _ _ un_closing.noDraw, PMF.pure_bind, onG_pure]
    split_ifs <;> rfl
  · rw [onG_bind, onG_run _ _ _ _ noDraw_realTables, PMF.pure_bind, PMF.pure_map]; rfl
theorem onG_score {v : Way} (hn : v.named = false) : onG .late A g w (score v A β e i P r x₀ t d₁ l rq) =
    if SameStage e i d₁ (digOf (seen .late A g w) (seenPub g w) A β e i P t d₁ l rq) then
      (tablesLaw (seen .late A g w) A β e i P l.pid r x₀ d₁ (digOf (seen .late A g w) (seenPub g w) A β e i P t d₁ l rq) v.tables).map fun T =>
        (ending (seen .late A g w) A β e i P r x₀ d₁ l rq (digOf (seen .late A g w) (seenPub g w) A β e i P t d₁ l rq) T, w)
    else .pure ((([], 0), β, { e with odd := True }), w) := by
  have ve {d₂ pl k c} : NoDraw (veils l.pid P d₂ pl k c) := (only_veils (U := Unstaged) fun _ _ => un_veil).noDraw
  simp only [score, hn, Bool.false_eq_true, if_false, scoreByDigest_eq, onG_bind, onG_run _ _ _ _ (only_begin (U := Unstaged) fun _ => trivial).noDraw,
    onG_run _ _ _ _ (noDraw_H _), onG_open _ _ _ _ (noDraw_picks ..), onG_run _ _ _ _ (only_claimed₀ (U := Unstaged) un_kits fun _ _ _ _ _ => trivial).noDraw,
    PMF.pure_bind, onG_rest]
  refine (apply_ite (PMF.bind · _) ..).trans (if_congr Iff.rfl ?_ (PMF.pure_bind ..))
  rw [PMF.bind_map, PMF.map]
  refine congrArg _ (funext fun T => ?_)
  simp only [comp, Option.elim, onG_bind, onG_run _ _ _ _ ve, PMF.pure_bind, onG_pure]; rfl
variable (x : Hash × Hash → Bundle Γ)
theorem stageAt_mixed : stageAt (seen .late A (mixed g x) w) = stageAt (seen .late A g w) := by
  funext d n k c; exact seen_mixed g x (only_H (x := .stage d n k c) trivial)
theorem askedAt_mixed : askedAt (seen .late A (mixed g x) w) rq = askedAt (seen .late A g w) rq := funext fun d => seen_mixed g x (only_H (x := .asked d rq) trivial)
theorem begun_mixed : begun (seen .late A (mixed g x) w) β i d₁ rq = begun (seen .late A g w) β i d₁ rq := seen_mixed g x (only_begin fun _ => trivial)
theorem digOf_mixed : digOf (seen .late A (mixed g x) w) (seenPub (mixed g x) w) A β e i P t d₁ l rq = digOf (seen .late A g w) (seenPub g w) A β e i P t d₁ l rq := by
  simp only [digOf, begun_mixed, seenPub_mixed, seen_mixed g x (only_claimed₀ un_kits fun _ _ _ _ _ => trivial), stageAt_mixed]
theorem ownO_mixed {pid z} : ownO (seen .late A (mixed g x) w) A P pid r x₀ z = ownO (seen .late A g w) A P pid r x₀ z := seen_mixed g x (only_own fun _ _ => un_realO)
theorem ending_mixed {z T} : ending (seen .late A (mixed g x) w) A β e i P r x₀ d₁ l rq z T = ending (seen .late A g w) A β e i P r x₀ d₁ l rq z T := by
  simp only [ending, record, begun_mixed, ownO_mixed, seen_mixed g x (only_veils fun _ _ => un_veil), askedAt_mixed]
theorem tablesLaw_mixed {pid z} : tablesLaw (seen .late A (mixed g x) w) A β e i P pid r x₀ d₁ z true = tablesLaw (seen .late A g w) A β e i P pid r x₀ d₁ z true := by
  simp only [tablesLaw, if_true, seen_mixed g x un_closing]
end Ogive.Three.Proof.RowsStep
