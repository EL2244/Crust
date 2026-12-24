import Gyre.Records.Quantum.Proof.FollowTools
import Gyre.Records.Quantum.Proof.FollowMove
/-! # Step.Quiet: the moves that the simulator plays on its shadow alone

Draws of link keys, answers to objections, attestations, approvals, endorsements, certificates and status reads make no move of
the late game. Each reads only what the shadow keeps as game 3 does, and makes the same draws. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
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
theorem quiet_sides [Inhabited π.kem.EK] (mv : Move p π) (hq : Move.Quiet mv) {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
    {P : _ → _ → Prop} (h : Cp P ((fun y => (y.1.1, { u.1 with state := y.1.2, book := y.2.1 }, y.2.2)) <$>
        walk T z (nth ω.2) True u.1 (drive enc mat Γ H E z.public mv u.1.state) u.1.book u.2)
      ((fun y => ((y.1.1, { v.1 with state := y.1.2, book := y.2.1 }), v.2)) <$>
        walk (cut T v.2) z 0 True v.1 (drive enc mat Γ H E z.public mv v.1.state) v.1.book [])) :
    Cp P (onT T (moveAt 3 z ω enc mat Γ H E mv u.1 u.2)) (sim T z ω mat Γ H E (mimic z enc mat Γ H E mv v.1) v.2) := by
  rw [moveAt_plain mv (by cases mv <;> simp_all [Move.Quiet])]
  have e : mimic z enc mat Γ H E mv v.1 = (do
      let ((o, s), book) ← run z v.1 (do drive enc mat Γ H E z.public (← sieve Γ H E v.1 mv) v.1.state) 0
      pure (o, { v.1 with state := s, book })) := by
    cases mv <;> first | rfl | exact hq.elim
  rw [e, shadowed_plain mv (by cases mv <;> simp_all [Move.Quiet]) v.1 0 v.2 [], ← bind_pure_comp]
  exact h

theorem Backed.more {ap ap' : List (Party p × Digest × (Rho × Vec 6 Fq) × Bytes)} (h : ap ⊆ ap') {x : Proc p π} {msg : Bytes}
    (b : Backed ap x msg) : Backed ap' x msg := fun hk =>
  (b hk).imp (fun a => h a) fun c => c.trans (Nat.add_le_add_left (Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, h hj.2⟩) _)
/-- A change of link keys, approvals and the book on both sides, with a longer list. -/
theorem Rel.renew {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} (R : Rel T z ω u v)
    {sd : Drawn p π} {ap : List (Party p × Digest × (Rho × Vec 6 Fq) × Bytes)} {st st' : State p π} {bk : Book p.N π} {l : Log p π}
    (hl : u.2 ⊆ l) (hap : u.1.state.approved ⊆ ap) (e : st = { u.1.state with seeds := sd, approved := ap })
    (e' : st' = { v.1.state with seeds := sd, approved := ap }) :
    Rel T z ω ({ u.1 with state := st, book := bk }, l) ({ v.1 with state := st', book := bk }, v.2) := by
  subst e e'
  exact { R with
    state := by rw [R.state]
    book := rfl
    procs := fun n x h => (R.procs n x h).imp fun _ a => ⟨a.1, a.2.disk rfl rfl hl⟩
    pads := fun n x y a b c d V e i hi hC => (R.pads n x y a b c d V e i hi hC).trans (padKey_congr ..)
    backed := fun x hx V hV msg hm => (R.backed x hx V hV msg hm).more hap }

section Signs
variable {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π}
theorem walk_signOn' {i : Party p} (hi : i ∉ p.C) (w : Use) (x : Node p π) (b l) : walk T z ν inlaid m (signOn enc i w x) b l =
    (fun σ => (σ, { b with signed := (i, enc (w, T.hash x)) :: b.signed }, (x, T.hash x) :: l)) <$> π.sig.sign (z.id i).2 (enc (w, T.hash x)) := by
  unfold signOn; rw [walk_bind', walk_node, pure_bind]; exact walk_sign hi _ _ _
theorem walk_signOn_corrupt {i : Party p} (hi : i ∈ p.C) (w : Use) (x : Node p π) (b l) :
    walk T z ν inlaid m (signOn enc i w x) b l = pure (none, b, (x, T.hash x) :: l) := by
  unfold signOn; rw [walk_bind', walk_node, pure_bind]; exact walk_sign_corrupt hi _ _ _
end Signs

theorem walk_key {ν inlaid} {m : Mem p π} (a : Slot π) (b l) :
    walk T z ν inlaid m (use (.key a)) b l = pure ((z.kem a).1, { b with shown := a :: b.shown }, l) := rfl
theorem Rel.seeds_eq {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} (R : Rel T z ω u v) :
    v.1.state.seeds = u.1.state.seeds := by rw [R.state]
theorem Rel.approved_eq {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} (R : Rel T z ω u v) :
    v.1.state.approved = u.1.state.approved := by rw [R.state]
theorem Rel.shadow_none {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} (R : Rel T z ω u v) {n : ℕ}
    (h : u.1.state.procs[n]? = none) : v.1.state.procs[n]? = none := by
  rw [List.getElem?_eq_none_iff] at h ⊢; rw [← R.shadows.length_eq]; exact h
theorem Rel.bookUpd {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} (R : Rel T z ω u v) {bk : Book p.N π} {l : Log p π}
    (hl : u.2 ⊆ l) : Rel T z ω ({ u.1 with book := bk }, l) ({ v.1 with book := bk }, v.2) := by
  refine R.renew (sd := u.1.state.seeds) (ap := u.1.state.approved) (st := u.1.state) (st' := v.1.state) hl (List.Subset.refl _) rfl ?_
  rw [← R.seeds_eq, ← R.approved_eq]

variable [Inhabited π.kem.EK]
/-- The two walks of a quiet move, related. -/
def QGoal (T : Table p π) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
    (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (mv : Move p π) (u : Mem p π × Log p π) (v : Mem p π × Late.State (kinds p π)) : Prop :=
  Cp (fun y y' => ¬ Clash y.2.2 → y.1 = y'.1.1 ∧ Rel T z ω y.2 (y'.1.2, y'.2))
    ((fun y => (y.1.1, { u.1 with state := y.1.2, book := y.2.1 }, y.2.2)) <$>
      walk T z (nth ω.2) True u.1 (drive enc mat Γ H E z.public mv u.1.state) u.1.book u.2)
    ((fun y => ((y.1.1, { v.1 with state := y.1.2, book := y.2.1 }), v.2)) <$>
      walk (cut T v.2) z 0 True v.1 (drive enc mat Γ H E z.public mv v.1.state) v.1.book [])

variable {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
theorem walk_draw (T : Table p π) (ν) (m : Mem p π) (i label origin old f t ids) {s : State p π} {σ} (e : s.seeds = σ) (b l) :
    let w := T.hash (.purpose label origin (parentV T old) f t ids)
    ∃ l', l <:+ l' ∧ walk T z ν True m (drive enc mat Γ H E z.public (.draw i label origin old f t ids) s) b l =
      if h : (i ∉ p.C ∧ i ∈ (seats z.public f t ids).members) ∧ (∀ x ∈ σ, ¬ (x.1 = i ∧ x.2.1 = w)) ∧ σ.length < π.slots then
        let a : Slot π := ⟨σ.length, h.2.2⟩; let x : Node p π := .link w (z.kem a).1
        (fun g => (({ ek := some (z.kem a).1, sigs := fun _ => g }, { s with seeds := σ ++ [(i, w, old.map (·.1), (z.kem a).1)] }),
          { b with shown := a :: b.shown, signed := (i, enc (.link, T.hash x)) :: b.signed }, (x, T.hash x) :: l')) <$>
          π.sig.sign (z.id i).2 (enc (.link, T.hash x))
      else pure (({}, s), b, l') := by
  subst e
  obtain ⟨l₁, a₁, e₁⟩ := (gives_purposeOf (T := T) (z := z) (ν := ν) (inlaid := True) (m := m) (b := b) label origin old f t ids).walk l
  refine ⟨l₁, a₁.1, ?_⟩
  simp only [drive, e₁]
  split
  · rename_i h
    simp only [walk_bind', walk_key, pure_bind, walk_signOn' h.1.1, bind_map_left, walk_pure]; rfl
  · rfl
theorem quiet_draw (hR : Rel T z ω u v) (i label origin old f t ids) : QGoal T z ω enc mat Γ H E (.draw i label origin old f t ids) u v := by
  obtain ⟨l₁, a₁, e₁⟩ := walk_draw (z := z) (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) T (nth ω.2) u.1 i label origin old f t ids
    (s := u.1.state) rfl u.1.book u.2
  obtain ⟨l₂, -, e₂⟩ := walk_draw (z := z) (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) (cut T v.2) 0 v.1 i label origin old f t ids
    hR.seeds_eq u.1.book []
  unfold QGoal
  rw [hR.book, e₁, e₂, cut_hash, show parentV (cut T v.2) old = parentV T old from rfl]
  split
  · simp only [Functor.map_map]
    refine Cp.eq_map _ _ _ fun σ _ => ?_
    dsimp only
    refine ⟨rfl, hR.renew (ap := u.1.state.approved) (List.Subset.trans a₁.subset (List.subset_cons_self _ _)) (List.Subset.refl _) rfl ?_⟩
    rw [← hR.approved_eq]
  · exact Cp.pure fun _ => ⟨rfl, hR.bookUpd a₁.subset⟩
theorem quiet_certify (hR : Rel T z ω u v) (i : Party p) (d : Digest) : QGoal T z ω enc mat Γ H E (.certify i d) u v := by
  unfold QGoal
  simp only [drive, walk_map', hR.book]
  by_cases hi : i ∈ p.C
  · rw [walk_sign_corrupt hi, walk_sign_corrupt hi]
    exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
  · rw [walk_sign hi, walk_sign hi]
    simp only [Functor.map_map]
    exact Cp.eq_map _ _ _ fun σ _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩

section Drives
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem drive_attest (keys : Public p.N π) (n y) (s : State p π) : drive enc mat Γ H E keys (.attest n y) s =
    match s.procs[n]? with
    | some x => x.batch.elim (pure ({}, s)) fun _ =>
        if y ∈ x.said then (fun σ => ({ sigs := fun _ => σ }, s)) <$> use (.sign x.party (enc (.statement, y))) else pure ({}, s)
    | none => pure ({}, s) := by
  cases hp : s.procs[n]? <;> simp only [drive, Move.proc, hp] <;> rfl
end Drives

theorem quiet_attest (hR : Rel T z ω u v) (n : ℕ) (y : Digest) : QGoal T z ω enc mat Γ H E (.attest n y) u v := by
  unfold QGoal
  rw [drive_attest, drive_attest, hR.book]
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
omit [Inhabited π.kem.EK]
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π} {bk : Book p.N π}
variable (T z ν inlaid m bk enc) in
/-- The reply to an answer on an objection, on fixed tables. -/
def answerV (x : Proc p π) (b : Batch p π) (l : Party p) (t : π.sig.Sig) : Sent p π :=
  match x.own.bind (·.2 l), b.M l with
  | some w, some mm => if checkedV z enc bk x.duty.who l .objection (T.hash (.objection (x.duty.who.keys l) (x.duty.who.vk x.party))) (some t) then
      { ct := some (π.wrap mm.2 (x.coins l)).1,
        keys := [x.out l + (show Key from rd T z ν inlaid m
          (.mask true (π.wrap mm.2 (x.coins l)).2 (π.wrap mm.2 (x.coins l)).1 b.sid (x.num x.party) (x.num l) w.kappa))] }
    else {}
  | _, _ => {}
theorem gives_answer (n : ℕ) (x : Proc p π) (b : Batch p π) (l : Party p) (t : π.sig.Sig) (s : State p π) :
    Gives T z ν inlaid m bk (step enc mat Γ H E n x b (.answer n l t) s) (answerV enc T z ν inlaid m bk x b l t, s) ∅ := by
  simp only [step, answerV]
  rcases h1 : x.own.bind (·.2 l) with _ | w <;> rcases h2 : b.M l with _ | mm <;> simp only
  · exact .done rfl (by simp)
  · exact .done rfl (by simp)
  · exact .done rfl (by simp)
  refine .next (gives_signedBy enc _ l .objection _ (some t)) ?_
  by_cases ok : checkedV z enc bk x.duty.who l .objection (T.hash (.objection (x.duty.who.keys l) (x.duty.who.vk x.party))) (some t)
  · simp only [ok, not_true_eq_false, if_false, if_true]
    exact .next (gives_masked true _ _ _ _ _ _) (.done rfl (by simp))
  · simp only [ok, not_false_eq_true, if_true, if_false]
    exact .done rfl (by simp)
end Answer

section Drives2
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem drive_answer (keys : Public p.N π) (n l t) (s : State p π) : drive enc mat Γ H E keys (.answer n l t) s =
    match s.procs[n]? with
    | some x => x.batch.elim (pure ({}, s)) fun b => step enc mat Γ H E n x b (.answer n l t) s
    | none => pure ({}, s) := by
  cases hp : s.procs[n]? <;> simp only [drive, Move.proc, hp]
end Drives2
theorem quiet_answer (hR : Rel T z ω u v) (n : ℕ) (l : Party p) (t : π.sig.Sig) : QGoal T z ω enc mat Γ H E (.answer n l t) u v := by
  have hrd (a K c sid i j k) : rd (cut T v.2) z 0 True v.1 (.mask a K c sid i j k) = rd T z (nth ω.2) True u.1 (.mask a K c sid i j k) :=
    rd_cut T z 0 (nth ω.2) True True v.1 u.1 v.2 _ hR.dealt trivial
  unfold QGoal
  rw [drive_answer, drive_answer, hR.book]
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
        (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) n x bt l t u.1.state) u.2
      obtain ⟨l₂, e₂, -⟩ := (gives_answer (T := cut T v.2) (z := z) (ν := 0) (inlaid := True) (m := v.1) (bk := u.1.book)
        (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) n { x with s1 := a, mine := b, points := d } bt l t v.1.state) []
      rw [hb] at e₂
      rw [e₁, e₂]
      simp only [map_pure]
      refine Cp.pure fun _ => ⟨?_, hR.bookUpd s₁.subset⟩
      simp only [answerV, cut_hash, hrd]
      rfl

/-- The reply to a status move. -/
def statusSent (s : State p π) (x : Proc p π) : Sent p π where
  seen := x.seen.map fun V => (V.rest, V.V)
  halted := x.halted
  names := (s.disk.filter (·.1.party = x.party)).map fun k => (k.1.name, k.1.rho, k.1.t)
section Drives3
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem drive_status (keys : Public p.N π) (n) (s : State p π) : drive enc mat Γ H E keys (.status n) s =
    match s.procs[n]? with
    | some x => pure (statusSent s x, s)
    | none => pure ({}, s) := by
  cases hp : s.procs[n]? <;> simp only [drive, Move.proc, hp] <;> rfl
theorem drive_approve (keys : Public p.N π) (n msg) (s : State p π) : drive enc mat Γ H E keys (.approve n msg) s =
    match s.procs[n]? with
    | some x => match x.duty.job with
      | .sign .. => (fun d => (({} : Sent p π), { s with
          procs := s.procs.set n { x with approved := some d }
          approved := (x.party, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), msg) :: s.approved })) <$> hash (.message msg)
      | _ => pure ({}, s)
    | none => pure ({}, s) := by
  cases hp : s.procs[n]? <;> simp only [drive, Move.proc, hp] <;> rfl
end Drives3

omit [Inhabited π.kem.EK] in
theorem Rel.names_eq (R : Rel T z ω u v) (i : Party p) :
    (v.1.state.disk.filter (·.1.party = i)).map (fun k => (k.1.name, k.1.rho, k.1.t)) =
      (u.1.state.disk.filter (·.1.party = i)).map (fun k => (k.1.name, k.1.rho, k.1.t)) := by
  have e (L : List (Held p π × Vec 5 Fq)) : (L.filter (·.1.party = i)).map (fun k => (k.1.name, k.1.rho, k.1.t)) =
      ((L.map (·.1)).filter (·.party = i)).map fun k => (k.name, k.rho, k.t) := by
    rw [List.filter_map, List.map_map]; rfl
  rw [e, e, R.shares]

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
    cases hj : x.duty.job with
    | keygen =>
      simp only [walk_pure]
      exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
    | reshare =>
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
        rfl rfl rfl rfl id { tw.disk rfl rfl sub with } (hR.pads n x y hx hy)
        (fun V hV m hm => hR.backed x (List.mem_of_getElem? hx) V hV m hm)
      have hl : { v.2 with procs := v.2.procs.set n y, log := v.2.log } = v.2 := by
        obtain ⟨hn, e⟩ := List.getElem?_eq_some_iff.1 hy
        rw [← e, List.set_getElem_self]
      rw [hl] at R1
      refine R1.renew (sd := u.1.state.seeds) (ap := (x.party, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), msg) :: u.1.state.approved)
        (List.Subset.refl _) (List.subset_cons_self _ _) rfl ?_
      simp only [hR.approved_eq, hR.seeds_eq]
theorem quiet_endorse (hR : Rel T z ω u v) (i : Party p) (d : Digest) (key : Rho × Vec 6 Fq) (msg : Bytes) :
    QGoal T z ω enc mat Γ H E (.endorse i d key msg) u v := by
  unfold QGoal
  simp only [drive, hR.book]
  by_cases hi : i ∈ p.C
  · simp only [if_pos hi, walk_pure]
    exact Cp.pure fun _ => ⟨rfl, hR.bookUpd (List.Subset.refl _)⟩
  have sub (a b) : u.2 ⊆ a :: b :: u.2 := List.Subset.trans (List.subset_cons_self _ _) (List.subset_cons_self _ _)
  simp only [if_neg hi, walk_bind', walk_node, cut_hash, pure_bind]
  simp only [walk_signOn' hi, cut_hash, bind_map_left, walk_pure, _root_.map_bind, map_pure]
  refine Cp.same _ fun σ => Cp.pure fun _ => ⟨rfl, hR.renew (sd := u.1.state.seeds) (sub _ _) (List.subset_cons_self _ _) rfl ?_⟩
  rw [← hR.seeds_eq, ← hR.approved_eq]

omit [Inhabited π.kem.EK] in
theorem step_quiet : Step.Quiet := by
  intro p π _ T z ω enc mat Γ _ H E _ _ _ mv hq u v hc ht _ hR
  refine mirrors_of T z ω enc mat Γ H E mv hc ht (quiet_sides mv hq ?_)
  cases mv with
  | draw i label origin old f t ids => exact quiet_draw hR i label origin old f t ids
  | answer n l t => exact quiet_answer hR n l t
  | attest n y => exact quiet_attest hR n y
  | approve n msg => exact quiet_approve hR n msg
  | endorse i d key msg => exact quiet_endorse hR i d key msg
  | certify i d => exact quiet_certify hR i d
  | status n => exact quiet_status hR n
  | _ => exact hq.elim
end Gyre.Records.Typed.Lifted
