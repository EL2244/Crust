import Gyre.Keyed.Quantum.Proof.FollowMove
import Gyre.Keyed.Quantum.Proof.Values
import Gyre.Keyed.Quantum.Proof.FollowTools
import Gyre.Keyed.Quantum.Proof.FollowReads
import Gyre.Keyed.Quantum.Proof.FollowLate
import Gyre.Keyed.Quantum.Proof.KeptDeal
/-! # The move pass, in game 3 and under the simulator -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

theorem drive_pass (keys : Public p.N π) (n τ) (s : State p π) : drive enc mat Γ H E keys (.pass n τ) s =
    match s.record, s.procs[n]? with
    | some c, some x => x.batch.elim (pure ({}, s)) fun b => step enc mat Γ H E c n x b (.pass n τ) s
    | _, _ => pure ({}, s) := by
  cases hr : s.record <;> cases hp : s.procs[n]? <;> simp only [drive, Move.proc, hr, hp] <;> rfl
theorem step_pass (c : Record p π) (n) (x : Proc p π) (b τ) (s : State p π) : step enc mat Γ H E c n x b (.pass n τ) s =
    match x.halted, x.seen with
    | false, some V => do
      let y ← vouching (place Γ H E x).2 b.sid V.V
      let .echo _ := (place Γ H E x).1 | pure ({}, s)
      if y ∈ x.said ∧ p.T ≤ #(insert x.party (← valid enc x b (fun _ => y) τ)) then
        (fun d => ({}, { s with procs := s.procs.set n { x with seen := some ⟨V.D, V.rest ++ [.echoed], d⟩ } })) <$> hash (.next V.V .echoed)
      else pure ({}, s)
    | _, _ => pure ({}, s) := by
  cases hh : x.halted <;> cases hs : x.seen <;> simp only [step, hh, hs] <;> rfl
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π} {bk : Book p.N π}
def vouchNode (x : Proc p π) (b : Batch p π) (V : Seen p) : Node p π := .statement (if (place Γ H E x).2 then 3 else 1) b.sid V.V 0
/-- The new first transcript after an echo. -/
def echoed (T : Table p π) (x : Proc p π) (V : Seen p) : Proc p π := { x with seen := some ⟨V.D, V.rest ++ [.echoed], T.hash (.next V.V .echoed)⟩ }
def PassOk (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π) (bk : Book p.N π) (x : Proc p π) (b : Batch p π)
    (V : Seen p) (τ : Proofs p π) : Prop :=
  (∃ k, (place Γ H E x).1 = .echo k) ∧ T.hash (vouchNode Γ H E x b V) ∈ x.said ∧
    p.T ≤ #(insert x.party (validV T z ν inlaid enc m bk x b (fun _ => T.hash (vouchNode Γ H E x b V)) τ))
theorem gives_step_pass (c : Record p π) (n : ℕ) (x : Proc p π) (b : Batch p π) (V : Seen p) (hh : x.halted = false) (hs : x.seen = some V)
    (τ) (s : State p π) :
    Gives T z ν inlaid m bk (step enc mat Γ H E c n x b (.pass n τ) s)
      (if PassOk enc Γ H E T z ν inlaid m bk x b V τ then (({} : Sent p π), { s with procs := s.procs.set n (echoed T x V) }) else ({}, s))
      {vouchNode Γ H E x b V} := by
  rw [step_pass, hh, hs]
  dsimp only
  refine .next (gives_vouching _ _ _) ?_
  split
  · rename_i k hk
    refine .next (gives_valid enc x b _ τ) ?_
    by_cases ok : T.hash (vouchNode Γ H E x b V) ∈ x.said ∧
        p.T ≤ #(insert x.party (validV T z ν inlaid enc m bk x b (fun _ => T.hash (vouchNode Γ H E x b V)) τ))
    · have : PassOk enc Γ H E T z ν inlaid m bk x b V τ := ⟨⟨k, hk⟩, ok⟩
      simp only [vouchNode] at ok this
      rw [if_pos ok, if_pos this]
      refine ((Gives.hash _).map _).mono ?_ (by simp [vouchNode])
      obtain ⟨⟩ := x; simp_all [echoed]
    · have : ¬ PassOk enc Γ H E T z ν inlaid m bk x b V τ := fun h => ok h.2
      simp only [vouchNode] at ok this
      rw [if_neg ok, if_neg this]
      exact .done rfl (by simp [vouchNode])
  · rename_i hk
    have : ¬ PassOk enc Γ H E T z ν inlaid m bk x b V τ := fun h => let ⟨k, e⟩ := h.1; hk k e
    rw [if_neg this]; exact .done rfl (by simp [vouchNode])
/-- The proofs after the sieve. -/
def sieved (T : Table p π) (m : Mem p π) (n : ℕ) (τ : Proofs p π) : Proofs p π := match m.state.procs[n]? with
  | some x => match x.batch, live x with
    | some b, some V => if (b.sid, x.party) ∈ m.opened then τ else valid' m.state x b (fun _ => T.hash (vouchNode Γ H E x b V)) τ
    | _, _ => τ
  | none => τ
theorem gives_sieve_pass (n τ) : Gives T z ν inlaid m bk (sieve Γ H E m (.pass n τ)) (.pass n (sieved Γ H E T m n τ)) ∅ := by
  cases hp : m.state.procs[n]? with
  | none => simp only [sieve, Move.proc, hp, sieved]; exact .pure _
  | some x =>
    cases hb : x.batch with
    | none => simp only [sieve, Move.proc, hp, hb, sieved]; exact .pure _
    | some b =>
      by_cases ho : (b.sid, x.party) ∈ m.opened
      · cases hs : live x <;> simp only [sieve, Move.proc, hp, hb, hs, ho, if_true, sieved] <;> exact .pure _
      · cases hs : live x with
        | none => simp only [sieve, Move.proc, hp, hb, hs, ho, if_false, sieved]; exact .pure _
        | some V =>
          simp only [sieve, Move.proc, hp, hb, hs, ho, if_false, sieved]
          exact ((gives_vouching _ _ _).map _).mono rfl (by simp)
/-- The result of the move pass. -/
def passed (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π) (n : ℕ) (τ : Proofs p π) : Sent p π × State p π :=
  match m.state.record, m.state.procs[n]? with
  | some _, some x => match x.batch, x.halted, x.seen with
    | some b, false, some V => if PassOk enc Γ H E T z ν inlaid m m.book x b V (sieved Γ H E T m n τ) then
        ({}, { m.state with procs := m.state.procs.set n (echoed T x V) }) else ({}, m.state)
    | _, _, _ => ({}, m.state)
  | _, _ => ({}, m.state)
def passNodes (m : Mem p π) (n : ℕ) : Set (Node p π) := {y | ∃ x b V, m.state.procs[n]? = some x ∧ x.batch = some b ∧ x.seen = some V ∧
  x.halted = false ∧ m.state.record.isSome ∧ y = vouchNode Γ H E x b V}
theorem gives_pass (keys : Public p.N π) (n τ) : Gives T z ν inlaid m m.book (do drive enc mat Γ H E keys (← sieve Γ H E m (.pass n τ)) m.state)
    (passed enc Γ H E T z ν inlaid m n τ) (passNodes Γ H E m n) := by
  refine .next (gives_sieve_pass Γ H E n τ) ?_
  rw [drive_pass]
  cases hr : m.state.record with
  | none => exact .done (by simp only [passed, hr]) (by intro y hy; simp [passNodes, hr] at hy)
  | some c =>
    cases hp : m.state.procs[n]? with
    | none => exact .done (by simp only [passed, hr, hp]) (by intro y hy; simp [passNodes, hp] at hy)
    | some x =>
      dsimp only
      cases hb : x.batch with
      | none =>
        dsimp only [Option.elim]
        refine .done ?_ ?_
        · simp only [passed, hr, hp, hb]
        · intro y hy
          obtain ⟨⟨x', b', V', e₁, e₂, -⟩, -⟩ := hy
          rw [hp] at e₁; cases e₁; rw [hb] at e₂; cases e₂
      | some b =>
        dsimp only [Option.elim]
        cases hh : x.halted with
        | true =>
          rw [step_pass, hh]
          exact .done (by simp only [passed, hr, hp, hb, hh]) (by intro y hy; simp [passNodes, hp, hb, hh] at hy)
        | false =>
          cases hs : x.seen with
          | none =>
            rw [step_pass, hh, hs]
            exact .done (by simp only [passed, hr, hp, hb, hh, hs]) (by intro y hy; simp [passNodes, hr, hp, hb, hh, hs] at hy)
          | some V =>
            refine (gives_step_pass (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (bk := m.book) enc mat Γ H E c n x b V hh hs _ m.state).mono (by simp [passed, hr, hp, hb, hh, hs]) ?_
            rintro y ⟨⟨x', b', V', e₁, e₂, e₃, -, -, rfl⟩, -⟩
            simp only [hp, Option.some.injEq] at e₁; subst e₁
            simp only [hb, hs, Option.some.injEq] at e₂ e₃; subst e₂ e₃; rfl
variable {ω : Late.Draws (kinds p π)}
theorem moveAt_pass (n τ) (m l) :
    onT T (moveAt 3 z ω enc mat Γ H E (.pass n τ) m l) = (fun y => (y.1.1, { m with state := y.1.2, book := y.2.1 }, y.2.2)) <$>
      walk T z (nth ω.2) True m (do drive enc mat Γ H E z.public (← sieve Γ H E m (.pass n τ)) m.state) m.book l := by
  rw [← eq_self (3 : Stage)]
  have e := onT_inside T z (nth ω.2) ((3 : Stage) = 3) m (do drive enc mat Γ H E z.public (← sieve Γ H E m (.pass n τ)) m.state) l
  unfold onT at e ⊢
  simp only [eq_self] at e
  simp only [moveAt, eq_self, Bool.false_eq_true, false_and, if_false]
  rw [if_neg (show ¬ ((3 : Stage).val < 2) by decide), via_map, e, Functor.map_map]
variable (z) in
theorem mimic_pass (n τ) (m : Mem p π) : mimic z enc mat Γ H E (.pass n τ) m = (do
    let ((o, s), book) ← run z m (do drive enc mat Γ H E z.public (← sieve Γ H E m (.pass n τ)) m.state) 0
    let y : Sent p π × Mem p π := (o, { m with state := s, book })
    if y.2.state.procs ≠ m.state.procs then (fun _ => y) <$> ideal (.pass n) else pure y) := by
  cases hr : m.state.record <;> cases hp : m.state.procs[n]? <;> simp only [mimic, Move.proc, hr, hp, LawfulMonad.bind_assoc, pure_bind]
variable {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} {ω : Late.Draws (kinds p π)}
/-- Any property of processes that reads no share, own row or points holds alike of game 3 and the shadow. -/
theorem shadow_exists (R : Rel T z ω u v) (P : Proc p π → Prop)
    (hP : ∀ w a b c, P { w with s1 := a, mine := b, points := c } ↔ P w) : (∃ w ∈ v.1.state.procs, P w) ↔ ∃ w ∈ u.1.state.procs, P w := by
  have F := R.shadows
  constructor
  · rintro ⟨w', hw', h⟩
    obtain ⟨w, hw, e⟩ := forall₂_right F hw'
    exact ⟨w, hw, (hP w _ _ _).1 (e ▸ h)⟩
  · rintro ⟨w, hw, h⟩
    obtain ⟨w', hw', e⟩ := forall₂_left F hw
    exact ⟨w', hw', e ▸ (hP w _ _ _).2 h⟩
theorem valid'_shadow (R : Rel T z ω u v) (x x' : Proc p π) (ex : x'.party = x.party) (b y τ) :
    valid' v.1.state x' b y τ = valid' u.1.state x b y τ := by
  funext i
  unfold valid'
  split
  · rename_i a _
    rw [ex]
    have := shadow_exists R (fun w => w.party = i ∧ w.batch.map (·.sid) = some b.sid ∧ y i ∈ w.said ∧ (w.keys x.party).isSome)
      (fun w _ _ _ => Iff.rfl)
    simp only [this]
  · rfl
theorem tagV_cut (s) (m m' : Mem p π) (ν ν' k sid i l y) : tagV (cut T s) z ν True m' k sid i l y = tagV T z ν' True m k sid i l y := by
  unfold tagV
  rw [rd_cut T z ν ν' True True m' m s (.tagKey ..) trivial, rd_cut T z ν ν' True True m' m s (.tag ..) trivial]
theorem validV_cut (s) (m m' : Mem p π) (ν ν' bk) (x x' : Proc p π) (e₁ : x'.party = x.party) (e₂ : x'.out = x.out) (b y τ) :
    validV (cut T s) z ν True enc m' bk x' b y τ = validV T z ν' True enc m bk x b y τ := by
  unfold validV; rw [e₁, e₂]
  congr 1; funext i
  split <;> first | rfl | (rw [tagV_cut])
theorem vouchNode_shadow (G : Γ.Good) (x : Proc p π) (a b c) (bt V) :
    vouchNode Γ H E { x with s1 := a, mine := b, points := c } bt V = vouchNode Γ H E x bt V := by
  unfold vouchNode; rw [(place_shadow G H E x a b c).1]
theorem sieved_shadow (G : Γ.Good) (R : Rel T z ω u v) {n x x'} (hx : u.1.state.procs[n]? = some x) (hx' : v.1.state.procs[n]? = some x')
    (hs : ∃ a b c, x' = { x with s1 := a, mine := b, points := c }) (s) (τ) :
    sieved Γ H E (cut T s) v.1 n τ = sieved Γ H E T u.1 n τ := by
  obtain ⟨a, b, c, rfl⟩ := hs
  have e₁ (bt V) := vouchNode_shadow Γ H E G x a b c bt V
  have ep : ({ x with s1 := a, mine := b, points := c } : Proc p π).party = x.party := rfl
  have eb : ({ x with s1 := a, mine := b, points := c } : Proc p π).batch = x.batch := rfl
  have es : live ({ x with s1 := a, mine := b, points := c } : Proc p π) = live x := rfl
  generalize ({ x with s1 := a, mine := b, points := c } : Proc p π) = x' at e₁ hx' ep eb es
  unfold sieved; rw [hx, hx']; dsimp only; rw [eb, es]
  cases x.batch with
  | none => rfl
  | some bt =>
    cases live x with
    | none => rfl
    | some V => dsimp only; rw [R.opened, e₁, cut_hash, valid'_shadow R x x' ep, ep]
theorem passOk_shadow (G : Γ.Good) (R : Rel T z ω u v) {x : Proc p π} (a b c) (ν ν' s bt V τ) :
    PassOk enc Γ H E (cut T s) z ν True v.1 v.1.book { x with s1 := a, mine := b, points := c } bt V τ ↔
      PassOk enc Γ H E T z ν' True u.1 u.1.book x bt V τ := by
  unfold PassOk
  rw [vouchNode_shadow Γ H E G, cut_hash, R.book, validV_cut enc s u.1 v.1 ν ν' u.1.book (x := x) (x' := { x with s1 := a, mine := b, points := c }) rfl rfl,
    echo_iff (place_shadow G H E x a b c).2]
/-- The move pass of the late game, for a process that stands at an echo. -/
def LPassOk (s : Late.State (kinds p π)) (y : Late.Proc (kinds p π)) (sid : Digest) (M : Late.Hellos (kinds p π)) (V : Late.Seen (kinds p π)) : Prop :=
  Late.Claim.vouch V.V ∈ y.said.map (·.1) ∧ p.T ≤ #{i | s.valid sid M (.vouch V.V) i}
def lechoed (T : Table p π) (y : Late.Proc (kinds p π)) (V : Late.Seen (kinds p π)) : Late.Proc (kinds p π) :=
  { y with seen := some { V with rest := V.rest ++ [.echoed], V := T.hash (.next V.V .echoed) } }
theorem lq_pass (ω : Late.Draws (kinds p π)) {s : Late.State (kinds p π)} {n y sid M V} (hy : s.procs[n]? = some y)
    (hb : y.batch = some (sid, M)) (hh : y.halted = false) (hs : y.seen = some V) (k) (hk : (Late.place Γ H E s y).1 = .echo k) :
    LQuiet T mat (Late.drive (format mat) Γ H E plainHook ω (.pass n) s ())
      (if LPassOk s y sid M V then (([] : List Fq), { s with procs := s.procs.set n (lechoed T y V) }, ()) else ([], s, ())) := by
  simp only [Late.drive, Late.Move.proc, hy, hb, Option.elim]
  simp only [Late.step, hh, hs, hk]
  by_cases ok : LPassOk s y sid M V
  · rw [if_pos ok]; rw [LPassOk] at ok; rw [if_pos ok]
    refine (((LQuiet.hash _).map _).map _).congr ?_
    obtain ⟨⟨⟩, _, _⟩ := y; simp only at hh; subst hh; rfl
  · rw [if_neg ok]; rw [LPassOk] at ok; rw [if_neg ok]
    exact .pure _
theorem says_vouch {l l' : Log p π} (sub : l ⊆ l') (hc : ¬ Clash l') {sid d V k} {a : Late.Claim (kinds p π)}
    (hN : (.statement k sid V 0, d) ∈ l') (hk : k ≠ 7) (h : Says l sid d a) : a = .vouch V := by
  cases a with
  | vouch V' =>
    obtain ⟨k', h', -⟩ := h
    obtain ⟨-, -, e, -⟩ := Node.statement.inj (same hc (sub h') hN)
    rw [e]
  | shares V' b =>
    obtain ⟨k', w, h₁, h₂⟩ := h
    obtain ⟨-, -, -, e⟩ := Node.statement.inj (same hc (sub h₁) hN)
    subst e; exact (nonzero hc (sub h₂)).elim
  | vote =>
    obtain ⟨e, -⟩ := Node.statement.inj (same hc (sub h) hN)
    exact (hk e.symm).elim
/-- A vouch that game 3 finds in a process's list is a claim of its twin. -/
theorem twin_vouch {c : Digest} {l l' : Log p π} {s : Late.State (kinds p π)} {x y} (tw : Twins c l s x y) (sub : l ⊆ l') (hc : ¬ Clash l')
    {b : Batch p π} (hb : x.batch = some b) {d V k} (hd : d ∈ x.said) (hN : (.statement k b.sid V 0, d) ∈ l') (hk : k ≠ 7) :
    Late.Claim.vouch V ∈ y.said.map (·.1) := by
  obtain ⟨a, ha, b', hb', e⟩ := forall₂_left tw.said hd
  rw [hb] at hb'; cases hb'
  exact List.mem_map.2 ⟨a, ha, says_vouch sub hc hN hk e⟩
/-- A dealer of game 3 that said the vouch makes its party count in the late game. -/
theorem dealer_counts (R : Rel T z ω u v) (S : Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2) (hν : Function.Injective ω.2)
    (hc : ¬ Clash u.2) {l' : Log p π} (sub : u.2 ⊆ l') (hc' : ¬ Clash l') {sid M i w d V k} (hM : (M i).isSome)
    (hw : Dealer u.1.state sid i w) (hd : d ∈ w.said) (hN : (.statement k sid V 0, d) ∈ l') (hk : k ≠ 7) :
    v.2.valid sid M (.vouch V) i := by
  obtain ⟨kk, hkk⟩ := List.getElem?_of_mem hw.1
  obtain ⟨bw, hbw, e⟩ := Option.map_eq_some_iff.1 hw.2.2
  obtain ⟨yw, hyw, tw⟩ := R.procs kk w hkk
  refine ⟨hM, .inr ⟨(yw, kk), ?_, ?_⟩⟩
  · rw [← hw.2.1, ← e]; exact R.member S hν hc hkk hyw hbw
  · exact twin_vouch tw sub hc' hbw hd (by rw [e]; exact hN) hk
theorem valid'_inl {s : State p π} {x : Proc p π} {b : Batch p π} {y τ i t} (h : valid' s x b y τ i = some (.inl t)) :
    i ∈ p.C ∨ ∃ w ∈ s.procs, w.party = i ∧ w.batch.map (·.sid) = some b.sid ∧ y i ∈ w.said ∧ (w.keys x.party).isSome := by
  unfold valid' at h
  split at h
  · split at h
    · assumption
    · cases h
  · simp_all
theorem valid'_inr {s : State p π} {x : Proc p π} {b : Batch p π} {y τ i sg} (h : valid' s x b y τ i = some (.inr sg)) : τ i = some (.inr sg) := by
  unfold valid' at h
  split at h
  · split at h <;> cases h
  · simp_all
theorem pass_late (he : Function.Injective enc) (R : Rel T z ω u v) (S : Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2)
    (hν : Function.Injective ω.2) (hc : ¬ Clash u.2) {n : ℕ} {x : Proc p π} {b : Batch p π} {V : Seen p} {y : Late.Proc (kinds p π)} {τ}
    {l' : Log p π} (af : After T u.2 l' {vouchNode Γ H E x b V}) (hc' : ¬ Clash l')
    (hx : u.1.state.procs[n]? = some x) (hb : x.batch = some b) (hh : x.halted = false) (hs : x.seen = some V)
    (hy : v.2.procs[n]? = some y) {VL : Late.Seen (kinds p π)} (hVL : VL.V = V.V)
    (ok : PassOk enc Γ H E T z (nth ω.2) True u.1 u.1.book x b V (sieved Γ H E T u.1 n τ)) : LPassOk v.2 y b.sid b.M VL := by
  obtain ⟨-, hd, hcount⟩ := ok
  have sub := af.1.subset
  have hN : (vouchNode Γ H E x b V, T.hash (vouchNode Γ H E x b V)) ∈ l' := af.2.1 _ rfl
  have hk : (if (place Γ H E x).2 then 3 else 1) ≠ 7 := by split <;> decide
  obtain ⟨y', hy', tw⟩ := R.procs n x hx
  cases hy.symm.trans hy'
  have hxm := List.mem_of_getElem? hx
  obtain ⟨nn, -, F⟩ := S.fine hxm
  obtain ⟨VD, Vh, Vr, VV⟩ := VL
  simp only at hVL; subst hVL
  refine ⟨twin_vouch tw sub hc' hb hd hN hk, le_trans hcount (card_le_card fun i hi => ?_)⟩
  simp only [mem_filter, mem_univ, true_and]
  rcases mem_insert.1 hi with rfl | hi
  · refine ⟨Option.isSome_iff_exists.2 ⟨_, (F.listed b hb).2.1⟩, .inr ⟨(y, n), R.member S hν hc hx hy hb, twin_vouch tw sub hc' hb hd hN hk⟩⟩
  obtain ⟨hM, hτ⟩ := (mem_filter.1 hi).2
  by_cases hC : i ∈ p.C
  · exact ⟨hM, .inl hC⟩
  have hop : (b.sid, x.party) ∉ u.1.opened := fun h => by
    have := S.halted (apart_of hν) hc hxm hb h; rw [hh] at this; cases this
  simp only [sieved, hx, hb, live, hh, hs, Bool.false_eq_true, if_false, if_neg hop] at hτ
  rcases hv : valid' u.1.state x b (fun _ => T.hash (vouchNode Γ H E x b V)) τ i with _ | t | sg
  · rw [hv] at hτ; exact hτ.elim
  · rcases valid'_inl hv with c | ⟨w, hw, h₁, h₂, h₃, -⟩
    · exact (hC c).elim
    · exact dealer_counts enc R S hν hc sub hc' hM ⟨hw, h₁, h₂⟩ h₃ hN hk
  · rw [hv] at hτ
    obtain ⟨w, hw, hw'⟩ := S.statement he af hc' hC (Set.mem_singleton _) hτ
    exact dealer_counts enc R S hν hc sub hc' hM hw hw' hN hk
theorem twins_echoed {c : Digest} {l l' : Log p π} {s : Late.State (kinds p π)} {x : Proc p π} {y : Late.Proc (kinds p π)} (tw : Twins c l s x y)
    (sub : l ⊆ l') {V : Seen p} {VL : Late.Seen (kinds p π)} (hs : x.seen = some V) (hys : y.seen = some VL) (ps) (ll) :
    Twins c l' { s with procs := ps, log := ll } (echoed T x V) (lechoed T y VL) := by
  have hsee := tw.seen
  rw [hs, hys] at hsee
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsee
  obtain ⟨e₁, e₂, e₃⟩ := hsee
  refine { tw.mono sub with key := tw.key, seen := ?_, views := ?_ }
  · simp only [lechoed, echoed, Option.map_some, e₁, e₂, e₃]
  · intro a ha
    have := tw.views a ha
    rw [hys] at this
    exact this.trans (List.prefix_append _ _)
/-- The end of a move that the simulator plays on its shadow first, and then in the late game if the shadow has moved. -/
theorem after_cp (mv' : Late.Move (kinds p π)) (r r' : Sent p π × State p π) (l₁ : Log p π)
    (h : ¬ Clash l₁ → r.1 = r'.1 ∧ (r'.2.procs = v.1.state.procs ∧ Rel T z ω ({ u.1 with state := r.2 }, l₁) ({ v.1 with state := r'.2 }, v.2) ∨
      r'.2.procs ≠ v.1.state.procs ∧ ∃ o t, LQuiet T mat (Late.drive (format mat) Γ H E plainHook ω mv' v.2 ()) (o, t, ()) ∧
        ∀ ll, Rel T z ω ({ u.1 with state := r.2 }, l₁) ({ v.1 with state := r'.2 }, { t with log := ll }))) :
    Cp (fun y y' => ¬ Clash y.2.2 → y.1 = y'.1.1 ∧ Rel T z ω y.2 (y'.1.2, y'.2))
      (pure (r.1, ({ u.1 with state := r.2, book := u.1.book } : Mem p π), l₁))
      (sim T ω mat Γ H E (if r'.2.procs ≠ v.1.state.procs then
        (fun _ => (r'.1, ({ v.1 with state := r'.2, book := v.1.book } : Mem p π))) <$> ideal mv'
        else pure (r'.1, ({ v.1 with state := r'.2, book := v.1.book } : Mem p π))) v.2) := by
  by_cases c : Clash l₁
  · exact Cp.of_leaves _ (Q := fun y => Clash y.2.2) c fun _ _ a b => (b a).elim
  obtain ⟨e, ⟨h₁, h₂⟩ | ⟨h₁, o, t, q, h₂⟩⟩ := h c
  · rw [if_neg (not_not.2 h₁), sim_pure]; exact Cp.pure fun _ => ⟨e, h₂⟩
  · obtain ⟨ll, q⟩ := q v.2.log
    rw [if_pos h₁, sim_map, sim_ideal, q]
    exact Cp.pure fun _ => ⟨e, h₂ ll⟩
theorem set_ne {A : Type} {l : List A} {n : ℕ} {a b : A} (h : l[n]? = some a) (ne : b ≠ a) : l.set n b ≠ l := fun e => by
  have := congrArg (·[n]?) e
  simp only [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, h, Option.some.injEq] at this
  exact ne this
/-- The cases in which a process cannot act, alike in game 3 and on the shadow. -/
theorem Rel.active (R : Rel T z ω u v) (n : ℕ) : (∃ c x a bb cc b V, u.1.state.record = some c ∧ v.1.state.record = some c ∧
      u.1.state.procs[n]? = some x ∧ v.1.state.procs[n]? = some { x with s1 := a, mine := bb, points := cc } ∧
      x.batch = some b ∧ x.halted = false ∧ x.seen = some V) ∨
    ∀ m : Mem p π, m = u.1 ∨ m = v.1 → ∀ c x b V, m.state.record = some c → m.state.procs[n]? = some x → x.batch = some b →
      x.halted = false → x.seen = some V → False := by
  have hrec : v.1.state.record = u.1.state.record := by rw [R.state]
  refine or_iff_not_imp_left.2 fun no m hm c x b V h₁ h₂ h₃ h₄ h₅ => no ?_
  rcases hm with rfl | rfl
  · obtain ⟨a, bb, cc, hx'⟩ := R.shadow h₂
    exact ⟨c, x, a, bb, cc, b, V, h₁, hrec.trans h₁, h₂, hx', h₃, h₄, h₅⟩
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀, u.1.state.procs[n]? = some x₀ :=
      ⟨_, List.getElem?_eq_getElem (R.shadows.length_eq ▸ (List.getElem?_eq_some_iff.1 h₂).1)⟩
    obtain ⟨a, bb, cc, hx'⟩ := R.shadow hx₀
    cases h₂.symm.trans hx'
    exact ⟨c, x₀, a, bb, cc, b, V, hrec.symm.trans h₁, h₁, hx₀, hx', h₃, h₄, h₅⟩
theorem passed_idle {T' ν'} {m : Mem p π} {n τ} (h : ∀ c x b V, m.state.record = some c → m.state.procs[n]? = some x → x.batch = some b →
    x.halted = false → x.seen = some V → False) : passed enc Γ H E T' z ν' True m n τ = ({}, m.state) := by
  unfold passed
  split
  · split
    · exact (h _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_›).elim
    · rfl
  · rfl
theorem pass_mirrors : Step.Pass := by
  intro p π T z ω enc mat Γ G H E hp hT hr he hν n τ u v hc S R
  refine mirrors_of T z ω enc mat Γ H E (.pass n τ) hc ?_
  obtain ⟨l₁, e₁, s₁, a₁, b₁⟩ := gives_pass (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := u.1) enc mat Γ H E z.public n τ u.2
  obtain ⟨l₂, e₂, -⟩ := gives_pass (T := cut T v.2) (z := z) (ν := 0) (inlaid := True) (m := v.1) enc mat Γ H E z.public n τ []
  rw [moveAt_pass, e₁, mimic_pass, sim_bind, sim_run T z ω mat Γ H E v.1 _ 0 v.2 [], e₂]
  simp only [map_pure, pure_bind]
  refine after_cp mat Γ H E _ _ _ l₁ fun hc' => ?_
  have still : Rel T z ω ({ u.1 with state := u.1.state }, l₁) ({ v.1 with state := v.1.state }, v.2) := R.mono_log s₁.subset
  rcases R.active n with ⟨c, x, a, bb, cc, b, V, r₁, r₂, hx, hx', hb, hh, hs⟩ | idle
  swap
  · rw [passed_idle enc Γ H E (idle _ (.inl rfl)), passed_idle enc Γ H E (idle _ (.inr rfl))]
    exact ⟨rfl, .inl ⟨rfl, still⟩⟩
  have ek : ∀ T' ν' (m : Mem p π) (x₀ : Proc p π), m.state.record = some c → m.state.procs[n]? = some x₀ → x₀.batch = some b →
      x₀.halted = false → x₀.seen = some V → passed enc Γ H E T' z ν' True m n τ =
        if PassOk enc Γ H E T' z ν' True m m.book x₀ b V (sieved Γ H E T' m n τ) then
          (({} : Sent p π), { m.state with procs := m.state.procs.set n (echoed T' x₀ V) }) else ({}, m.state) := by
    intro T' ν' m x₀ h₁ h₂ h₃ h₄ h₅; simp only [passed, h₁, h₂, h₃, h₄, h₅]
  rw [ek T _ u.1 x r₁ hx hb hh hs, ek (cut T v.2) 0 v.1 _ r₂ hx' hb hh hs, sieved_shadow Γ H E G R hx hx' ⟨a, bb, cc, rfl⟩]
  have iff := passOk_shadow enc Γ H E G R (x := x) a bb cc 0 (nth ω.2) v.2 b V (sieved Γ H E T u.1 n τ)
  by_cases ok : PassOk enc Γ H E T z (nth ω.2) True u.1 u.1.book x b V (sieved Γ H E T u.1 n τ)
  swap
  · rw [if_neg ok, if_neg (mt iff.1 ok)]; exact ⟨rfl, .inl ⟨rfl, still⟩⟩
  rw [if_pos ok, if_pos (iff.2 ok)]
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  have hsee := tw.seen
  rw [hs] at hsee
  obtain ⟨VL, hys, eV⟩ := Option.map_eq_some_iff.1 hsee
  have hVL : VL.V = V.V := (Prod.mk.inj (Prod.mk.inj eV).2).2
  obtain ⟨k, hk⟩ := ok.1
  have q := lq_pass (T := T) mat Γ H E ω hy (by rw [tw.batch, hb]; rfl) (tw.halted.trans hh) hys k
    (by rw [place_twin Γ H E tw fun _ => by rw [hb]; rfl]; exact hk)
  rw [if_pos (pass_late enc Γ H E he R S hν hc ⟨s₁, fun w hw => a₁ w ⟨x, b, V, hx, hb, hs, hh, by rw [r₁]; rfl, hw⟩, b₁⟩ hc' hx hb hh hs hy hVL ok)] at q
  refine ⟨rfl, .inr ⟨set_ne hx' fun e => ?_, _, _, q, fun ll => ?_⟩⟩
  · have := congrArg (fun w : Proc p π => w.seen.map (·.rest.length)) e
    simp [echoed, hs] at this
  · refine R.advance hx hx' hy s₁.subset rfl rfl rfl rfl rfl rfl (twins_echoed tw s₁.subset hs hys _ ll)
      (fun b' hb' _ i hi => R.pads n x y hx hy b' hb' (by rw [hs]; rfl) i hi) fun W hW msg hm => ?_
    cases hW
    exact R.backed x (List.mem_of_getElem? hx) V hs msg (by simpa using hm)
end Gyre.Keyed.Typed.Lifted
