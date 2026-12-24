import Gyre.Keyed.Quantum.Proof.FollowTools
import Gyre.Keyed.Quantum.Proof.FollowMove
/-! # Step.Quiet: the moves that the simulator plays on its shadow alone

Links, records, answers to objections, attestations, approvals, endorsements, certificates and status reads make no move of
the late game. Each reads only what the shadow keeps as game 3 does, and makes the same draws. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β γ δ : Type}

theorem Cp.eq_map {P : γ → δ → Prop} (c : Shut α) (f : α → γ) (g : α → δ) (h : ∀ a, P (f a) (g a)) : Cp P (f <$> c) (g <$> c) := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact Cp.same c fun a => Cp.pure (h a)

section Walk
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π}
theorem walk_bind' (c : Code p π α) (f : α → Code p π β) (b l) :
    walk T z ν inlaid m (c >>= f) b l = walk T z ν inlaid m c b l >>= fun y => walk T z ν inlaid m (f y.1) y.2.1 y.2.2 := by
  unfold walk; rw [serve_seq]
theorem walk_map' (f : α → β) (c : Code p π α) (b l) :
    walk T z ν inlaid m (f <$> c) b l = (fun y => (f y.1, y.2)) <$> walk T z ν inlaid m c b l := by
  unfold walk; rw [serve_map]
theorem walk_sign {i : Party p} (hi : i ∉ p.C) (t : Bytes) (b l) : walk T z ν inlaid m (use (.sign i t)) b l =
    (fun σ => (σ, { b with signed := (i, t) :: b.signed }, l)) <$> π.sig.sign (z.id i).2 t := by
  unfold walk use
  simp only [serve_call, hostC, service, serveWith, if_neg hi, closed_self, Functor.map_map]
theorem walk_sign_corrupt {i : Party p} (hi : i ∈ p.C) (t : Bytes) (b l) : walk T z ν inlaid m (use (.sign i t)) b l = pure (none, b, l) := by
  unfold walk use
  simp only [serve_call, hostC, service, serveWith, if_pos hi]; rfl
theorem walk_node (x : Node p π) (b l) : walk T z ν inlaid m (hash x) b l = pure (T.hash x, b, (x, T.hash x) :: l) := rfl
end Walk

variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {enc : Use × Digest → Bytes}
  {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The two sides of a quiet move, as walks. -/
theorem quiet_sides (mv : Move p π) (hq : Move.Quiet mv) {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
    {P : _ → _ → Prop} (h : Cp P ((fun y => (y.1.1, { u.1 with state := y.1.2, book := y.2.1 }, y.2.2)) <$>
        walk T z (nth ω.2) True u.1 (drive enc mat Γ H E z.public mv u.1.state) u.1.book u.2)
      ((fun y => ((y.1.1, { v.1 with state := y.1.2, book := y.2.1 }), v.2)) <$>
        walk (cut T v.2) z 0 True v.1 (drive enc mat Γ H E z.public mv v.1.state) v.1.book [])) :
    Cp P (onT T (moveAt 3 z ω enc mat Γ H E mv u.1 u.2)) (sim T ω mat Γ H E (mimic z enc mat Γ H E mv v.1) v.2) := by
  rw [moveAt_plain mv (by cases mv <;> simp_all [Move.Quiet])]
  have e : mimic z enc mat Γ H E mv v.1 = (do
      let ((o, s), book) ← run z v.1 (do drive enc mat Γ H E z.public (← sieve Γ H E v.1 mv) v.1.state) 0
      pure (o, { v.1 with state := s, book })) := by
    cases mv <;> first | rfl | exact hq.elim
  rw [e, shadowed_plain mv (by cases mv <;> simp_all [Move.Quiet]) v.1 0 v.2 [], ← bind_pure_comp]
  exact h

theorem Backed.mono {ap ap' : List (Party p × (Rho × Vec 6 Fq) × Bytes)} (h : ap ⊆ ap') {x : Proc p π} {msg : Bytes}
    (b : Backed ap x msg) : Backed ap' x msg := fun hk =>
  (b hk).imp (fun a => h a) fun c => c.trans (Nat.add_le_add_left (Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact h hj) _)
/-- A change of links, approvals and the book on both sides, with a longer list. -/
theorem Rel.renew {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} (R : Rel T z ω u v)
    {lk : Finset (Party p)} {ap : List (Party p × (Rho × Vec 6 Fq) × Bytes)} {st st' : State p π} {bk : Book p.N π} {l : Log p π}
    (hl : u.2 ⊆ l) (hap : u.1.state.approved ⊆ ap) (e : st = { u.1.state with linked := lk, approved := ap })
    (e' : st' = { v.1.state with linked := lk, approved := ap }) :
    Rel T z ω ({ u.1 with state := st, book := bk }, l) ({ v.1 with state := st', book := bk }, v.2) := by
  subst e e'
  exact { R with
    state := by rw [R.state]
    book := rfl
    procs := fun n x h => (R.procs n x h).imp fun _ a => ⟨a.1, a.2.disk rfl hl⟩
    pads := fun n x y a b c d e i hi => (R.pads n x y a b c d e i hi).trans (padKey_congr ..)
    backed := fun x hx V hV msg hm => (R.backed x hx V hV msg hm).mono hap
    names := fun k hk => (R.names k hk).imp fun _ => .imp fun _ a => ⟨hl a.1, hl a.2⟩ }

section Signs
variable {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π}
theorem walk_signOn' {i : Party p} (hi : i ∉ p.C) (w : Use) (x : Node p π) (b l) : walk T z ν inlaid m (signOn enc i w x) b l =
    (fun σ => (σ, { b with signed := (i, enc (w, T.hash x)) :: b.signed }, (x, T.hash x) :: l)) <$> π.sig.sign (z.id i).2 (enc (w, T.hash x)) := by
  unfold signOn; rw [walk_bind', walk_node, pure_bind]; exact walk_sign hi _ _ _
theorem walk_signOn_corrupt {i : Party p} (hi : i ∈ p.C) (w : Use) (x : Node p π) (b l) :
    walk T z ν inlaid m (signOn enc i w x) b l = pure (none, b, (x, T.hash x) :: l) := by
  unfold signOn; rw [walk_bind', walk_node, pure_bind]; exact walk_sign_corrupt hi _ _ _
end Signs

/-- The two walks of a quiet move, related. -/
def QGoal (T : Table p π) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
    (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (mv : Move p π) (u : Mem p π × Log p π) (v : Mem p π × Late.State (kinds p π)) : Prop :=
  Cp (fun y y' => ¬ Clash y.2.2 → y.1 = y'.1.1 ∧ Rel T z ω y.2 (y'.1.2, y'.2))
    ((fun y => (y.1.1, { u.1 with state := y.1.2, book := y.2.1 }, y.2.2)) <$>
      walk T z (nth ω.2) True u.1 (drive enc mat Γ H E z.public mv u.1.state) u.1.book u.2)
    ((fun y => ((y.1.1, { v.1 with state := y.1.2, book := y.2.1 }), v.2)) <$>
      walk (cut T v.2) z 0 True v.1 (drive enc mat Γ H E z.public mv v.1.state) v.1.book [])

variable {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
theorem quiet_link (hR : Rel T z ω u v) (i : Party p) (w : Bytes) : QGoal T z ω enc mat Γ H E (.link i w) u v := by
  have hlink : v.1.state.linked = u.1.state.linked := by rw [hR.state]
  have happ : v.1.state.approved = u.1.state.approved := by rw [hR.state]
  unfold QGoal
  simp only [drive, hlink]
  by_cases hcnd : i ∉ p.C ∧ i ∉ u.1.state.linked
  · rw [if_pos hcnd, if_pos hcnd, walk_map', walk_map', walk_signOn' hcnd.1, walk_signOn' hcnd.1, cut_hash, hR.book]
    simp only [Functor.map_map]
    refine Cp.eq_map _ _ _ fun σ _ => ?_
    dsimp only
    refine ⟨rfl, hR.renew (lk := insert i u.1.state.linked) (ap := u.1.state.approved) (List.subset_cons_self _ _) (List.Subset.refl _) ?_ ?_⟩
    · rfl
    · rw [← happ]
  · rw [if_neg hcnd, if_neg hcnd, walk_pure, walk_pure]
    exact Cp.pure fun _ => ⟨rfl, hR⟩
theorem quiet_certify (hR : Rel T z ω u v) (i : Party p) (d : Digest) : QGoal T z ω enc mat Γ H E (.certify i d) u v := by
  have hlink : v.1.state.linked = u.1.state.linked := by rw [hR.state]
  have happ : v.1.state.approved = u.1.state.approved := by rw [hR.state]
  unfold QGoal
  simp only [drive, walk_map', hR.book]
  by_cases hi : i ∈ p.C
  · rw [walk_sign_corrupt hi, walk_sign_corrupt hi]
    refine Cp.pure fun _ => ?_
    dsimp only
    refine ⟨rfl, hR.renew (lk := u.1.state.linked) (ap := u.1.state.approved) (List.Subset.refl _) (List.Subset.refl _) ?_ ?_⟩
    · rfl
    · rw [← hlink, ← happ]
  · rw [walk_sign hi, walk_sign hi]
    simp only [Functor.map_map]
    refine Cp.eq_map _ _ _ fun σ _ => ?_
    dsimp only
    refine ⟨rfl, hR.renew (lk := u.1.state.linked) (ap := u.1.state.approved) (List.Subset.refl _) (List.Subset.refl _) ?_ ?_⟩
    · rfl
    · rw [← hlink, ← happ]

theorem Rel.shadow_none {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} (R : Rel T z ω u v) {n : ℕ}
    (h : u.1.state.procs[n]? = none) : v.1.state.procs[n]? = none := by
  rw [List.getElem?_eq_none_iff] at h ⊢; rw [← R.shadows.length_eq]; exact h
theorem Rel.bookUpd {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} (R : Rel T z ω u v) {bk : Book p.N π} {l : Log p π}
    (hl : u.2 ⊆ l) : Rel T z ω ({ u.1 with book := bk }, l) ({ v.1 with book := bk }, v.2) := by
  have hlink : v.1.state.linked = u.1.state.linked := by rw [R.state]
  have happ : v.1.state.approved = u.1.state.approved := by rw [R.state]
  refine R.renew (lk := u.1.state.linked) (ap := u.1.state.approved) (st := u.1.state) (st' := v.1.state) hl (List.Subset.refl _) rfl ?_
  rw [← hlink, ← happ]

section Drives
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem drive_attest (keys : Public p.N π) (n y) (s : State p π) : drive enc mat Γ H E keys (.attest n y) s =
    match s.record, s.procs[n]? with
    | some _, some x => x.batch.elim (pure ({}, s)) fun _ =>
        if y ∈ x.said then (fun σ => ({ sigs := fun _ => σ }, s)) <$> use (.sign x.party (enc (.statement, y))) else pure ({}, s)
    | _, _ => pure ({}, s) := by
  cases hr : s.record <;> cases hp : s.procs[n]? <;> simp only [drive, Move.proc, hr, hp] <;> rfl
end Drives

variable {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
theorem quiet_attest (hR : Rel T z ω u v) (n : ℕ) (y : Digest) : QGoal T z ω enc mat Γ H E (.attest n y) u v := by
  have hrec : v.1.state.record = u.1.state.record := by rw [hR.state]
  unfold QGoal
  rw [drive_attest, drive_attest, hrec, hR.book]
  cases hr : u.1.state.record with
  | none =>
    simp only [walk_pure]
    exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
  | some c =>
    cases hx : u.1.state.procs[n]? with
    | none =>
      rw [hR.shadow_none hx]
      simp only [walk_pure]
      exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
    | some x =>
      obtain ⟨a, b, d, hx'⟩ := hR.shadow hx
      rw [hx']
      dsimp only
      cases hb : x.batch with
      | none =>
        simp only [Option.elim, walk_pure]
        exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
      | some bt =>
        simp only [Option.elim]
        by_cases hy : y ∈ x.said
        · rw [if_pos hy, if_pos hy, walk_map', walk_map']
          by_cases hi : x.party ∈ p.C
          · rw [walk_sign_corrupt hi, walk_sign_corrupt hi]
            exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
          · rw [walk_sign hi, walk_sign hi]
            simp only [Functor.map_map]
            exact Cp.eq_map _ _ _ fun σ _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
        · rw [if_neg hy, if_neg hy, walk_pure, walk_pure]
          exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩

section Answer
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π} {bk : Book p.N π}
variable (T z ν inlaid m bk enc) in
/-- The reply to an answer on an objection, on fixed tables. -/
def answerV (c : Record p π) (x : Proc p π) (b : Batch p π) (l : Party p) (t : π.sig.Sig) : Sent p π :=
  match x.own.bind (·.2 l), b.M l with
  | some w, some mm => if checkedV z enc bk l .objection (T.hash (.objection (c.keys l).2 (c.keys x.party).1)) (some t) then
      { ct := some (π.wrap mm.2 (x.coins l)).1,
        keys := [x.out l + (show Key from rd T z ν inlaid m (.mask true (π.wrap mm.2 (x.coins l)).2 (π.wrap mm.2 (x.coins l)).1 b.sid x.party l w.kappa))] }
    else {}
  | _, _ => {}
theorem gives_answer (c : Record p π) (n : ℕ) (x : Proc p π) (b : Batch p π) (l : Party p) (t : π.sig.Sig) (s : State p π) :
    Gives T z ν inlaid m bk (step enc mat Γ H E c n x b (.answer n l t) s) (answerV enc T z ν inlaid m bk c x b l t, s) ∅ := by
  simp only [step, answerV]
  rcases h1 : x.own.bind (·.2 l) with _ | w <;> rcases h2 : b.M l with _ | mm <;> simp only
  · exact .done rfl (by simp)
  · exact .done rfl (by simp)
  · exact .done rfl (by simp)
  refine .next (gives_signedBy enc l .objection _ (some t)) ?_
  by_cases ok : checkedV z enc bk l .objection (T.hash (.objection (c.keys l).2 (c.keys x.party).1)) (some t)
  · simp only [ok, not_true_eq_false, if_false, if_true]
    exact .next (gives_masked true _ _ _ _ _ _) (.done rfl (by simp))
  · simp only [ok, not_false_eq_true, if_true, if_false]
    exact .done rfl (by simp)
end Answer

section Drives2
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem drive_answer (keys : Public p.N π) (n l t) (s : State p π) : drive enc mat Γ H E keys (.answer n l t) s =
    match s.record, s.procs[n]? with
    | some c, some x => x.batch.elim (pure ({}, s)) fun b => step enc mat Γ H E c n x b (.answer n l t) s
    | _, _ => pure ({}, s) := by
  cases hr : s.record <;> cases hp : s.procs[n]? <;> simp only [drive, Move.proc, hr, hp]
end Drives2
theorem quiet_answer {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} (hR : Rel T z ω u v) (n : ℕ) (l : Party p)
    (t : π.sig.Sig) : QGoal T z ω enc mat Γ H E (.answer n l t) u v := by
  have hrec : v.1.state.record = u.1.state.record := by rw [hR.state]
  have hrd : ∀ y : In p π, (match y with | .stream .. | .pad .. | .nonce .. => False | _ => True) →
      rd (cut T v.2) z 0 True v.1 y = rd T z (nth ω.2) True u.1 y := fun y h => rd_cut T z 0 (nth ω.2) True True v.1 u.1 v.2 y h
  unfold QGoal
  rw [drive_answer, drive_answer, hrec, hR.book]
  cases hr : u.1.state.record with
  | none =>
    simp only [walk_pure]
    exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
  | some c =>
    cases hx : u.1.state.procs[n]? with
    | none =>
      rw [hR.shadow_none hx]
      simp only [walk_pure]
      exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
    | some x =>
      obtain ⟨a, b, d, hx'⟩ := hR.shadow hx
      rw [hx']
      dsimp only
      cases hb : x.batch with
      | none =>
        simp only [Option.elim, walk_pure]
        exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
      | some bt =>
        simp only [Option.elim]
        obtain ⟨l₁, e₁, s₁, -⟩ := (gives_answer (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := u.1) (bk := u.1.book)
          (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) c n x bt l t u.1.state) u.2
        obtain ⟨l₂, e₂, -⟩ := (gives_answer (T := cut T v.2) (z := z) (ν := 0) (inlaid := True) (m := v.1) (bk := u.1.book)
          (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) c n { x with s1 := a, mine := b, points := d } bt l t v.1.state) []
        rw [hb] at e₂
        rw [e₁, e₂]
        simp only [map_pure]
        refine Cp.pure fun _ => ⟨?_, hR.bookUpd s₁.subset⟩
        simp only [answerV, cut_hash, hrd]

/-- The reply to a status move. -/
def statusSent (s : State p π) (x : Proc p π) : Sent p π where
  seen := x.seen.map fun V => (V.rest, V.V)
  halted := x.halted
  names := (s.disk.filter (·.party = x.party)).map fun k => (k.name, k.rho, k.t)
section Drives3
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem drive_status (keys : Public p.N π) (n) (s : State p π) : drive enc mat Γ H E keys (.status n) s =
    match s.procs[n]? with
    | some x => pure (statusSent s x, s)
    | none => pure ({}, s) := by
  cases hr : s.record <;> cases hp : s.procs[n]? <;> simp only [drive, Move.proc, hr, hp] <;> rfl
theorem drive_approve (keys : Public p.N π) (n msg) (s : State p π) : drive enc mat Γ H E keys (.approve n msg) s =
    match s.procs[n]? with
    | some x => match x.job with
      | .sign .. => (fun d => (({} : Sent p π), { s with procs := s.procs.set n { x with approved := some d }, approved := (x.party, (x.key.1, x.key.2.1), msg) :: s.approved })) <$> hash (.message msg)
      | .keygen => pure ({}, s)
    | none => pure ({}, s) := by
  cases hr : s.record <;> cases hp : s.procs[n]? <;> simp only [drive, Move.proc, hr, hp] <;> rfl
theorem step_record (c' : Record p π) (n) (x : Proc p π) (b) (c : Record p π) (s : State p π) :
    step enc mat Γ H E c' n x b (.record c) s = pure ({}, s) := by
  cases hh : x.halted <;> cases hs : x.seen <;> simp only [step, hh, hs]
theorem drive_record (keys : Public p.N π) (c) (s : State p π) : drive enc mat Γ H E keys (.record c) s =
    match s.record with
    | none => if ∀ i ∉ p.C, (c.keys i).1 = (keys i).1 then
        (fun _ => (({} : Sent p π), { s with record := some c })) <$> each p.N fun i => use (.enrol i (c.keys i).1 (c.keys i).2)
      else pure ({}, s)
    | some _ => pure ({}, s) := by
  cases hr : s.record with
  | none => simp only [drive, hr]
  | some c' =>
    cases hp : s.procs[0]? with
    | none => simp only [drive, Move.proc, hr, hp]
    | some x =>
      simp only [drive, Move.proc, hr, hp]
      cases x.batch <;> simp only [Option.elim, step_record]
end Drives3

theorem Rel.names_eq {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} (R : Rel T z ω u v) (i : Party p) :
    (v.1.state.disk.filter (·.party = i)).map (fun k => (k.name, k.rho, k.t)) =
      (u.1.state.disk.filter (·.party = i)).map (fun k => (k.name, k.rho, k.t)) := by
  have := R.shares
  generalize u.1.state.disk = l, v.1.state.disk = l' at this
  induction this with
  | nil => rfl
  | @cons k k' _ _ h _ ih =>
    have e₁ : k'.party = k.party := by rw [h]
    have e₂ : (k'.name, k'.rho, k'.t) = (k.name, k.rho, k.t) := by rw [h]
    simp only [List.filter_cons, e₁]
    split <;> simp only [List.map_cons, e₂, ih]

variable {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
theorem quiet_status (hR : Rel T z ω u v) (n : ℕ) : QGoal T z ω enc mat Γ H E (.status n) u v := by
  unfold QGoal
  rw [drive_status, drive_status]
  cases hx : u.1.state.procs[n]? with
  | none =>
    rw [hR.shadow_none hx]
    simp only [walk_pure]
    exact Cp.pure fun _ => ⟨rfl, hR⟩
  | some x =>
    obtain ⟨a, b, d, hx'⟩ := hR.shadow hx
    rw [hx']
    simp only [walk_pure]
    refine Cp.pure fun _ => ⟨?_, hR⟩
    simp only [statusSent, hR.names_eq]
theorem quiet_approve (hR : Rel T z ω u v) (n : ℕ) (msg : Bytes) : QGoal T z ω enc mat Γ H E (.approve n msg) u v := by
  unfold QGoal
  rw [drive_approve, drive_approve, hR.book]
  cases hx : u.1.state.procs[n]? with
  | none =>
    rw [hR.shadow_none hx]
    simp only [walk_pure]
    exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
  | some x =>
    obtain ⟨a, b, d, hx'⟩ := hR.shadow hx
    rw [hx']
    dsimp only
    cases hj : x.job with
    | keygen =>
      simp only [walk_pure]
      exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
    | sign name w B =>
      simp only [walk_map', walk_node, cut_hash, map_pure]
      refine Cp.pure fun _ => ?_
      dsimp only
      refine ⟨rfl, ?_⟩
      obtain ⟨y, hy, tw⟩ := hR.procs n x hx
      have sub : u.2 ⊆ (Node.message msg, T.hash (.message msg)) :: u.2 := List.subset_cons_self _ _
      have R1 := hR.advance (x₁ := { x with approved := some (T.hash (.message msg)) }) (y₁ := y) (ll := v.2.log) hx hx' hy sub
        rfl rfl rfl rfl rfl rfl { tw.disk rfl sub with } (fun b hb hs i hi => hR.pads n x y hx hy b hb hs i hi)
        (fun V hV m hm => hR.backed x (List.mem_of_getElem? hx) V hV m hm)
      have hl : { v.2 with procs := v.2.procs.set n y, log := v.2.log } = v.2 := by
        obtain ⟨hn, e⟩ := List.getElem?_eq_some_iff.1 hy
        rw [← e, List.set_getElem_self]
      rw [hl] at R1
      refine R1.renew (lk := u.1.state.linked) (ap := (x.party, (x.key.1, x.key.2.1), msg) :: u.1.state.approved)
        (List.Subset.refl _) (List.subset_cons_self _ _) ?_ ?_
      · simp only [hj]
      · have happ : v.1.state.approved = u.1.state.approved := by rw [hR.state]
        have hlink : v.1.state.linked = u.1.state.linked := by rw [hR.state]
        simp only [happ, hlink, hj]
theorem quiet_endorse (hR : Rel T z ω u v) (i : Party p) (name : Digest) (msg : Bytes) :
    QGoal T z ω enc mat Γ H E (.endorse i name msg) u v := by
  have hlink : v.1.state.linked = u.1.state.linked := by rw [hR.state]
  have happ : v.1.state.approved = u.1.state.approved := by rw [hR.state]
  have hrec : v.1.state.record = u.1.state.record := by rw [hR.state]
  unfold QGoal
  simp only [drive, hR.book]
  rw [show Option.map (·.name) v.1.state.record = Option.map (·.name) u.1.state.record by rw [hrec]]
  have hs := hR.stored i name
  cases hk : u.1.state.stored i name with
  | none =>
    rw [hk, Option.map_none, Option.map_eq_none_iff] at hs
    rw [hs]
    simp only [Option.elim, walk_pure]
    exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
  | some k =>
    rw [hk, Option.map_some] at hs
    obtain ⟨k', hk', e⟩ := Option.map_eq_some_iff.1 hs
    simp only [Prod.mk.injEq] at e
    rw [hk']
    simp only [Option.elim, e.2.2.1, e.2.2.2, walk_bind', walk_node, cut_hash, pure_bind]
    by_cases hi : i ∈ p.C
    · simp only [walk_signOn_corrupt hi, pure_bind, walk_pure, cut_hash]
      refine Cp.pure fun _ => ?_
      dsimp only
      refine ⟨rfl, hR.renew (lk := u.1.state.linked) (ap := (i, (k.rho, k.t), msg) :: u.1.state.approved) ?_
        (List.subset_cons_self _ _) ?_ ?_⟩
      · exact List.Subset.trans (List.subset_cons_self _ _) (List.subset_cons_self _ _)
      · rfl
      · rw [← hlink, ← happ]
    · simp only [walk_signOn' hi, cut_hash, bind_map_left, walk_pure, _root_.map_bind, map_pure]
      refine Cp.same _ fun σ => Cp.pure fun _ => ?_
      dsimp only
      refine ⟨rfl, hR.renew (lk := u.1.state.linked) (ap := (i, (k.rho, k.t), msg) :: u.1.state.approved) ?_
        (List.subset_cons_self _ _) ?_ ?_⟩
      · exact List.Subset.trans (List.subset_cons_self _ _) (List.subset_cons_self _ _)
      · rfl
      · rw [← hlink, ← happ]

section Plain
variable {T T' : Table p π} {z : Seeds p.N π} {ν ν' : ℕ → Digest} {inlaid inlaid' : Prop} {m m' : Mem p π}
/-- Code that calls only the service keeps the list, whatever it was. -/
theorem walk_services {c : Code p π α} (h : c.Calls Sum.isRight 0) (b : Book p.N π) (l : Log p π) :
    walk T z ν inlaid m c b l = (fun y => (y.1, y.2.1, l)) <$> walk T z ν inlaid m c b [] := by
  induction c generalizing b with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun x => ih x (h x) b)
  | ask x k ih =>
    rcases x with x | x
    · have e : ∀ b' l', walk T z ν inlaid m (.ask (.inl x) k) b' l' =
          (service p.C True True z x b' >>= fun r => walk T z ν inlaid m (k r.1) r.2 l') := fun b' l' => by
        unfold walk; simp only [Prog.serve, hostC, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]; rfl
      rw [e, e, _root_.map_bind]
      exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2)
    · exact absurd h.1 (by simp)
/-- Code that calls only the service walks alike on any tables and memories. -/
theorem walk_services_eq {c : Code p π α} (h : c.Calls Sum.isRight 0) (b : Book p.N π) (l : Log p π) :
    walk T z ν inlaid m c b l = walk T' z ν' inlaid' m' c b l := by
  induction c generalizing b l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun x => ih x (h x) b l)
  | ask x k ih =>
    rcases x with x | x
    · show (hostC T z ν inlaid m (.inl x) (b, l)).bind _ = (hostC T' z ν' inlaid' m' (.inl x) (b, l)).bind _
      simp only [hostC]
      exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2.1 r.2.2)
    · exact absurd h.1 (by simp)
end Plain

theorem Rel.recordSet {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} (R : Rel T z ω u v)
    (hp : u.1.state.procs = []) (hf : u.1.state.first = []) (c : Record p π) (bk : Book p.N π) :
    Rel T z ω ({ u.1 with state := { u.1.state with record := some c }, book := bk }, u.2)
      ({ v.1 with state := { v.1.state with record := some c }, book := bk }, v.2) :=
  { R with
    state := by rw [R.state]
    book := rfl
    procs := fun n x h => by simp only [hp, List.getElem?_nil, reduceCtorEq] at h
    first := by simp only [R.first, hf, List.map_nil]
    pads := fun n x y h => by simp only [hp, List.getElem?_nil, reduceCtorEq] at h
    backed := fun x hx => by simp only [hp, List.not_mem_nil] at hx
    filled := fun n x x' h => by simp only [hp, List.getElem?_nil, reduceCtorEq] at h }

variable {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
theorem quiet_record (hR : Rel T z ω u v) (hs : Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2) (c : Record p π) :
    QGoal T z ω enc mat Γ H E (.record c) u v := by
  have hrec : v.1.state.record = u.1.state.record := by rw [hR.state]
  unfold QGoal
  rw [drive_record, drive_record, hrec, hR.book]
  cases hr : u.1.state.record with
  | some c' =>
    simp only [walk_pure]
    exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
  | none =>
    have hp : u.1.state.procs = [] := by
      by_contra h; obtain ⟨c₀, hc₀, -⟩ := hs.record h; rw [hr] at hc₀; cases hc₀
    have hf : u.1.state.first = [] := hs.early hr
    dsimp only
    split
    · have hc : (each p.N fun i => use (π := π) (.enrol i (c.keys i).1 (c.keys i).2)).Calls Sum.isRight 0 := by
        refine (Prog.Calls.each (a := 0) fun _ => ?_).mono (by simp)
        exact Prog.Calls.call_zero rfl 0
      rw [walk_map', walk_map', walk_services (T := T) hc,
        walk_services_eq (T := cut T v.2) (ν := 0) (inlaid := True) (m := v.1) (T' := T) (ν' := nth ω.2) (inlaid' := True) (m' := u.1) hc]
      simp only [Functor.map_map]
      refine Cp.eq_map _ _ _ fun y _ => ?_
      dsimp only
      exact ⟨rfl, hR.recordSet hp hf c y.2.1⟩
    · simp only [walk_pure]
      exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩

theorem step_quiet : Step.Quiet := by
  intro p π T z ω enc mat Γ _ H E _ _ _ _ _ mv hq u v hc hs hR
  refine mirrors_of T z ω enc mat Γ H E mv hc (quiet_sides mv hq ?_)
  cases mv with
  | link i w => exact quiet_link hR i w
  | record c => exact quiet_record hR hs c
  | answer n l t => exact quiet_answer hR n l t
  | attest n y => exact quiet_attest hR n y
  | approve n msg => exact quiet_approve hR n msg
  | endorse i name msg => exact quiet_endorse hR i name msg
  | certify i d => exact quiet_certify hR i d
  | status n => exact quiet_status hR n
  | _ => exact hq.elim
end Gyre.Keyed.Typed.Lifted
