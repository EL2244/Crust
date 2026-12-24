import Sylvanite.Proof.Math.Nizk.Adapter
import Sylvanite.Spec.Leak.Nizk
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.PkCert.Key
/-! The prover that also returns what it shows makes the same calls, and what it shows is a
function of the tape and the messages. -/
set_option linter.unusedSectionVars false
namespace Sylvanite

namespace Comp
variable {Q : Type} {R : Q → Type} {α β S : Type}

theorem Slots.of_map {slot : Q → S} (f : α → β) {c : Comp Q R α} {A : Set S}
    (h : Slots slot (f <$> c) A) : Slots slot c A := by
  induction c generalizing A with
  | pure a => exact .pure _ _
  | query q k ih => cases h with | query _ _ _ hq hk => exact .query _ _ _ hq fun r => ih r (hk r)
  | sample p k _ => cases h

theorem Cost.of_map {w : Q → ℕ} (f : α → β) {c : Comp Q R α} {n : ℕ}
    (h : Cost w (f <$> c) n) : Cost w c n := by
  induction c generalizing n with
  | pure a => exact .pure _ _
  | query q k ih => cases h with | query _ _ _ hk => exact .query _ _ _ fun r => ih r (hk r)
  | sample p k ih => cases h with | sample _ _ _ hk => exact .sample _ _ _ fun r => ih r (hk r)

theorem trace_map (H : ∀ q, R q) (f : α → β) (c : Comp Q R α) :
    (f <$> c).trace H = (f (c.trace H).1, (c.trace H).2) := trace_seq H c _

end Comp

namespace Nizk.Iop
variable {St Wit Coins Msg Part Leaf X : Type} (P : Iop St Wit Coins Msg Part Leaf X)
  [Inhabited X] [Inhabited Msg] [Inhabited Leaf]

section
variable {D : Type} [Inhabited D]

/-- `b` makes the calls of the prover after the first, and returns `out` of the tape, its messages
and its proof. -/
structure Runs {γ : Type} (st : St) (w : Wit)
    (out : P.Tape D → List Msg → Option (Proof Msg Part D) → γ)
    (b : Coins → D → Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) γ) : Prop where
  slots : ∀ c h₀, Comp.Slots slotOf (b c h₀) P.slots
  cost : ∀ c h₀, (b c h₀).QBound (2 * 2 ^ P.logN + 2 * P.n + P.maxNonce)
  trace : ∀ c h₀ t, (b c h₀).trace (P.ans t) =
    (out t (P.transcript st w c (P.tapeXs t)) ((P.body st w c h₀).trace (P.ans t)).1,
      ((P.body st w c h₀).trace (P.ans t)).2)

theorem runs_body (st w) : P.Runs (D := D) st w (fun _ _ π => π) (P.body st w) :=
  ⟨P.slots_body st w, fun c h₀ => (qbound_prove (D := D) P st w c).of_query.2 h₀, fun _ _ _ => rfl⟩
end

variable (shown : St → List Msg → List X → Words) (tried : X → Words)

theorem snd_roundsL (st w c) (r : ℕ) (h : Digest) (ms : List Msg) (xs : List X) :
    Prod.snd <$> P.roundsL shown romOracle st w c r h ms xs =
      P.rounds romOracle st w c r h ms xs := by
  induction r generalizing h ms xs with
  | zero => rfl
  | succ r ih =>
    simp only [roundsL, rounds, map_bind, ← ih]
    congr 1; funext x
    split_ifs
    · simp only [map_bind, map_pure, bind_pure_comp, Functor.map_map]
    · rfl

theorem snd_findNonceL (h : Digest) (r s : ℕ) :
    Prod.snd <$> P.findNonceL (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h r s =
      P.findNonce romOracle h r s := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    simp only [findNonceL, findNonce, map_bind, ← ih]
    congr 1; funext x
    split_ifs
    · rfl
    · simp only [map_bind, map_pure, bind_pure_comp, Functor.map_map]

/-- `lastSteps` with what it shows. -/
def lastL (tr : ℕ → Digest) (parts : List ℕ → List Part) : Option (Digest × List Msg × List X) →
    Comp (Q St Msg Leaf Digest) (Ans St Msg Leaf Digest X) (Words × Option (Proof Msg Part Digest))
  | none => pure ([], none)
  | some (h, ms, _) => (fun g => (g.1 ++ g.2.elim [] fun y => tried y.2,
      g.2.bind fun y => (P.pos y.2).map fun S =>
        { rt := tr 1, msgs := ms, nonce := y.1, parts := parts S
          sibs := Merkle.siblings P.logN tr S })) <$> P.findNonceL romOracle h P.maxNonce 0

theorem snd_lastL (tr parts o) : Prod.snd <$> P.lastL (St := St) (Leaf := Leaf) tried tr parts o =
    P.lastSteps tr parts o := by
  rcases o with _ | ⟨h, ms, xs⟩
  · rfl
  · simp only [lastL, lastSteps, Functor.map_map, ← P.snd_findNonceL, bind_map_left]
    rw [← bind_pure_comp]
    congr 1; funext g
    rcases g.2 with _ | ⟨s, x⟩
    · rfl
    · dsimp only [Option.bind_some]; cases P.pos x <;> rfl

/-- `proveL` after its first call. -/
def bodyL (st : St) (w : Wit) (c : Coins) (h₀ : Digest) :
    Comp (Q St Msg Leaf Digest) (Ans St Msg Leaf Digest X)
      (Words × Option (Proof Msg Part Digest)) := do
  let ds ← P.hashLeaves romOracle (P.leaf st w c)
  let t ← Merkle.build (fun i a b => romOracle.hash (.node i a b)) P.logN
    (fun x => ds.getD x default)
  let h₁ ← romOracle.hash (.root h₀ (t 1))
  let o ← P.roundsL shown romOracle st w c P.n h₁ [] []
  (fun f => (o.1 ++ f.1, f.2)) <$>
    P.lastL tried t (fun S => S.map fun i => P.part (P.leaf st w c i)) o.2

theorem proveL_eq (st w c) : P.proveL shown tried romOracle st w c =
    romOracle.hash (.init st) >>= P.bodyL shown tried st w c := by
  simp only [proveL, bodyL]
  congr 1; funext h₀; congr 1; funext ds; congr 1; funext t; congr 1; funext h₁; congr 1; funext o
  rcases o.2 with _ | ⟨h, ms, xs⟩
  · exact congrArg (fun l => (pure (l, none) : Comp _ _ _)) (List.append_nil _).symm
  · simp only [lastL, Functor.map_map]
    rw [← bind_pure_comp]
    congr 1; funext ⟨l, g⟩
    rcases g with _ | ⟨s, x⟩
    · exact congrArg (fun l => (pure (l, none) : Comp _ _ _)) (by simp)
    · exact congrArg (fun l => (pure (l, _) : Comp _ _ _)) (List.append_assoc ..)

theorem snd_bodyL (st w c h₀) : Prod.snd <$> P.bodyL shown tried st w c h₀ = P.body st w c h₀ := by
  have e (tr parts o) : (fun f => f.2) <$> P.lastL (St := St) (Leaf := Leaf) tried tr parts o =
    P.lastSteps tr parts o := P.snd_lastL tried tr parts o
  simp only [bodyL, body, afterLeaves, map_bind, Functor.map_map, ← P.snd_roundsL shown,
    bind_map_left, e]
  rfl

/-- What a run shows, from the tape and the messages. -/
noncomputable def shownBy (st : St) (t : P.Tape Digest) (ms : List Msg) : Words :=
  let o := (((P.script ms).roundsL shown romOracle st () () P.n (at' t.2.1 0) [] []).trace
    (P.ans t)).1
  o.1 ++ ((P.lastL (St := St) (Leaf := Leaf) tried default (fun _ => []) o.2).trace (P.ans t)).1.1

theorem trace_lastL (t : P.Tape Digest) (tr tr' parts parts' o) :
    ((P.lastL (St := St) (Leaf := Leaf) tried tr parts o).trace (P.ans t)).1.1 =
      ((P.lastL (St := St) (Leaf := Leaf) tried tr' parts' o).trace (P.ans t)).1.1 := by
  rcases o with _ | ⟨h, ms, xs⟩
  · rfl
  · simp only [lastL, Comp.trace_map]

theorem trace_roundsL_succ (t : P.Tape Digest) (st w c) (r : ℕ) (h : Digest) (ms : List Msg)
    (xs : List X) :
    ((P.roundsL shown romOracle st w c (r + 1) h ms xs).trace (P.ans t)).1.1 =
      let x := at' t.2.2.1 xs.length
      let mi := P.msg st w c (xs ++ [x])
      if P.ok st (ms ++ [mi]) (xs ++ [x]) then
        shown st (ms ++ [mi]) (xs ++ [x]) ++
          ((P.roundsL shown romOracle st w c r (at' t.2.1 (xs.length + 1)) (ms ++ [mi])
            (xs ++ [x])).trace (P.ans t)).1.1
      else shown st (ms ++ [mi]) (xs ++ [x]) := by
  extract_lets x mi
  show (Comp.trace (P.ans t) (if P.ok st (ms ++ [mi]) (xs ++ [x]) then
    romOracle.hash (.absorb xs.length h mi) >>= fun h' =>
      P.roundsL shown romOracle st w c r h' (ms ++ [mi]) (xs ++ [x]) >>= fun o =>
        pure (shown st (ms ++ [mi]) (xs ++ [x]) ++ o.1, o.2)
    else pure (shown st (ms ++ [mi]) (xs ++ [x]), none))).1.1 = _
  split_ifs
  · rw [Comp.trace_seq, Comp.trace_seq]; rfl
  · rfl

theorem trace_roundsL_script (t : P.Tape Digest) (st w c) (r : ℕ) (h : Digest) (ms : List Msg)
    (xs : List X) (hr : xs.length + r = P.n) (hx : xs = (P.tapeXs t).take xs.length) :
    (((P.script (P.transcript st w c (P.tapeXs t))).roundsL shown romOracle st () () r h ms
      xs).trace (P.ans t)).1.1 = ((P.roundsL shown romOracle st w c r h ms xs).trace (P.ans t)).1.1 := by
  induction r generalizing h ms xs with
  | zero => rfl
  | succ r ih =>
    have hl : xs.length < P.n := by omega
    have hx' : xs ++ [at' t.2.2.1 xs.length] = (P.tapeXs t).take (xs.length + 1) := by
      rw [List.take_add_one, ← hx]
      simp [tapeXs, at', hl]
    have hm : (P.script (P.transcript st w c (P.tapeXs t))).msg st () ()
        (xs ++ [at' t.2.2.1 xs.length]) = P.msg st w c (xs ++ [at' t.2.2.1 xs.length]) := by
      rw [hx']
      simp [script, transcript, tapeXs, List.getD, hl]
    have := (P.script (P.transcript st w c (P.tapeXs t))).trace_roundsL_succ shown t st () () r h
      ms xs
    rw [trace_roundsL_succ]
    refine this.trans ?_
    dsimp only
    rw [← ih _ _ _ (by simp; omega) (by simpa using hx'), ← hm]
    rfl

theorem runs_bodyL (st w) :
    P.Runs st w (fun t ms π => (P.shownBy shown tried st t ms, π)) (P.bodyL shown tried st w) where
  slots c h₀ := .of_map Prod.snd (P.snd_bodyL shown tried st w c h₀ ▸ P.slots_body st w c h₀)
  cost c h₀ := .of_map Prod.snd (P.snd_bodyL shown tried st w c h₀ ▸ (P.runs_body st w).cost c h₀)
  trace c h₀ t := by
    rw [← P.snd_bodyL shown tried, Comp.trace_map]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    have e := P.trace_rounds_script t st w c P.n (at' t.2.1 0) [] [] (by simp) (by simp)
    rw [← snd_roundsL _ shown, ← snd_roundsL _ shown, Comp.trace_map, Comp.trace_map] at e
    simp only [bodyL, Comp.trace_seq, Comp.trace_map, trace_hash, shownBy, ans]
    rw [P.trace_roundsL_script shown t st w c P.n _ [] [] (by simp) (by simp),
      (Prod.mk.inj e).1, P.trace_lastL tried]

end Nizk.Iop
end Sylvanite
