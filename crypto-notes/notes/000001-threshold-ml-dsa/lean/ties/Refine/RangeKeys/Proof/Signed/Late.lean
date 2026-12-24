import Refine.RangeKeys.Proof.Signed.Steps
/-! # Rounds 5 to 9 of the run, and signing -/
noncomputable section
namespace Refine.RangeKeys.Signed
open Aeneas Aeneas.Std Result Common Rust range_keys Spec Code Bridge Classical Function
open Refine.Nilas (label first)
open Honest (Run facts got)
variable {P : Honest.Published} {grp : shape.Group} {l : Fin 4}

section Free
variable (W : Oracles) (s : ℕ → Bytes → Bytes → (Fin 32 → Fin 256) → Option Bytes) (g : Group)
def Unsigned : Call → Prop | .join .. | .deal .. | .vouch .. => False | _ => True
/-- Steps that sign nothing do not read the signer. -/
theorem step_free (x : Local) (c : Call) (h : Unsigned c) : step W g x c = step { W with sign := s } g x c := by
  cases x <;> cases c <;> first | rfl | exact h.elim
theorem answer_pk (req : Bytes) (x : Signer) : (answer W g req x).2.pk = x.pk := by
  have hold_pk : ∀ v tags, (hold W g v tags x).2.pk = x.pk := fun v tags => by
    unfold hold; split <;> try rfl
    split <;> rfl
  have charge_pk : ∀ v ops y, (charge W g v ops y).2.pk = y.pk := fun v ops y => by unfold charge; dsimp only; split_ifs <;> rfl
  rw [answer_eq]; split <;> try rfl
  dsimp only
  split
  · rfl
  rename_i v _ _ _
  have h1 := hold_pk v (req.drop (5 + 51 * (g.f + 1)))
  split <;> (rename_i y e; rw [e] at h1)
  · exact h1
  have h2 : (if y.nonces[v]!.stage = .Held then charge W g v (cut req 5 (5 + 51 * (g.f + 1) - 5)) y else (.ok (), y)).2.pk =
      y.pk := by split; exact charge_pk ..; rfl
  split <;> (rename_i e; rw [e] at h2; exact h2.trans h1)
end Free
theorem step_O (S : Setup P) {x : Local} {c : Call} (hx : x.sid = (R P).sid) (h : Unsigned c) :
    step (Q P x.sid) (g P) x c = step (O P) (g P) x c := by
  rw [hx, S.sid]; exact step_free _ _ _ _ _ h
theorem f1 : (R P).g.f = 1 := show (4 - 1) / 3 = 1 from rfl
theorem plain {c : Ask} {r : Bytes} (h : toSign c r = none) (b : r.length ≤ Usize.max) : out c r = r ∧ r.length ≤ Usize.max :=
  ⟨by simp only [out, h], b⟩
theorem listed {e} (h : e ∈ [("range-keys/deal", (R P).sid ++ (R P).dealReq ++ (R P).S.flatMap fun i =>
    headerDig (R P).O (R P).sid i ((R P).header i)), ("range-keys/plan", (R P).deal ++ (R P).planReq), ("range-keys/group", zeros 128),
    ("range-keys/request", (R P).planDig ++ (R P).mu ++ (R P).request)]) : e ∈ strings P :=
  List.mem_append_right _ (List.mem_cons_of_mem _ h)
theorem cm_zero (S : Setup P) (i a : ℕ) : ((R P).lot i a).cm = zeros 64 := by
  unfold Run.lot form
  rw [S.sid, show (R P).O = O P from rfl]
  split <;> dsimp only
  · rw [(S.commits ..).1]
  · rw [(S.commits ..).2]
theorem index0 (x : Bytes) : number ((le 4 0 ++ x).take 4) = 0 := by rw [List.take_left' (le_length 4 0), number_le, Nat.zero_mod]
theorem vouch_free (S : Setup P) (hl : l ≠ 3) : ((R P).keyOpened (l.val + 1)).vouch (Q P (zeros 64)) (g P)
    ⟨quad.no, (k l).1, zeros 64⟩ ((R P).ops (R P).keyPlaces) (zeros 32) =
      .ok ((R P).signer (l.val + 1), Nilas.formatted (label "range-keys/vouch") (statement (g P) (R P).pk (R P).τ)) := by
  have e := ((facts (R P)).keys S.vouches.toDeals).vouch _ (mem_S hl)
  rw [if_pos (S.vouches.vouch _ (mem_S hl)), id_eq, rnd_eq] at e
  obtain ⟨_, e1, e⟩ := bind_ok e
  split_ifs at e with c
  obtain ⟨t, e2, e⟩ := bind_ok e
  obtain ⟨σ, -, e⟩ := bind_ok e
  have e := (Prod.mk.inj (Except.ok.inj e)).1
  have pk : (PK.of (g P).a t).encode = (R P).pk := congrArg Signer.pk e
  have e2' : openKey (Q P (zeros 64)) ((R P).keyOpened (l.val + 1)).session.sid ((R P).keyOpened (l.val + 1)).plan.makers
    ((R P).keyOpened (l.val + 1)).lots ((R P).keyOpened (l.val + 1)).digests ((R P).ops (R P).keyPlaces)
    ((R P).keyOpened (l.val + 1)).plan.sum = .ok t := e2
  have sg : Identity.sign (Q P (zeros 64)) ⟨quad.no, (k l).1, zeros 64⟩ "range-keys/vouch" (statement (g P) (R P).pk (R P).τ) (zeros 32) =
      .ok (Nilas.formatted (label "range-keys/vouch") (statement (g P) (R P).pk (R P).τ)) := by
    have l1 : (label "range-keys/vouch").length = 16 := by decide
    have l2 : (g P).h.length = 64 := S.vouches.ok.2.2.2.2.2.1
    have l3 : (R P).pk.length = 1952 := encode_length _
    have l4 : (R P).τ.bytes.length = 17 := by
      rw [show (R P).τ = ⟨0, 0, []⟩ from rfl]; simp [Nilas.Terms.bytes, Nilas.le]
    simp only [Identity.sign, Q, tabled, based, Witness.zeros_len, if_true]
    rw [if_pos (by simp only [Nilas.formatted, statement, List.length_cons, List.length_append, l1, l2, l3, l4]; omega)]
  rw [KeyOpened.vouch, show ((R P).keyOpened (l.val + 1)).session.on (g P) = .ok () from e1]
  simp only [Bind.bind, Except.bind]
  rw [if_neg (show ¬ (g P).key ((R P).keyOpened (l.val + 1)).session.links.me ≠ (k l).1 from c), e2']
  dsimp only
  rw [pk, show ((R P).keyOpened (l.val + 1)).session.terms = (R P).τ from rfl, sg,
    show (Q P (zeros 64)).h = (R P).O.h from rfl]
  simp only [Run.signer, Run.keyOpened, pure, Except.pure]

theorem late (_hw : Wide) (S : Setup P) (hg : GroupIs grp (g P)) : Late P grp := by
  have F := facts (R P)
  have D := S.vouches.toDeals
  have fair := S.vouches.toFair
  have L := F.lays fair
  have W := F.answers D
  have v0 : (R P).v = 0 := rfl
  have sa := fun st l => (Honest.signing_at fair L st l).2
  rw [v0] at sa
  refine ⟨fun q hq => round_at hg (G := fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial) fun s l hl b _ hx _ => ?_,
    fun q hq => (round_at hg (y := fun l => .spared ((R P).echoed l)) (N' := fun _ t => (R P).deal ∈ t.echoed)
      (G := fun _ t => (R P).deal ∈ t.echoed) (fun _ _ h => h)
      (fun _ _ h => h) fun s l hl b G hx hN => ?_).mono (fun _ h => h) fun _ h => ⟨h.1, fun j hj => ⟨(h.2 j hj).1, trivial⟩⟩,
    fun q hq => round_at hg (G := fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial) fun s l hl b _ hx _ => ?_,
    fun q hq => (round_at hg (y := fun l => .opened ((R P).keyOpened l)) (N' := fun _ t => (R P).planDig ∈ t.echoed)
      (G := fun _ t => (R P).planDig ∈ t.echoed) (fun _ _ h => h)
      (fun _ _ h => h) fun s l hl b G hx hN => ?_).mono (fun _ h => h) fun _ h => ⟨h.1, fun j hj => ⟨(h.2 j hj).1, trivial⟩⟩,
    fun q hq => round_at hg (G := fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial) fun s l hl b _ hx _ => ?_,
    fun q hq => round_at hg (G := fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial) fun s l hl b _ hx hN => ?_,
    fun q hq => round_at hg (G := fun _ => Asked P) (fun _ _ h => h) (fun _ _ h => h) fun s l hl b G hx hN => ?_,
    fun q hq => (round_at hg (y := fun l => .signer (answer (O P) (g P) (bytes q.val) ((R P).signing .Held l)).2)
      (N' := fun _ => Asked P) (G := fun _ => Asked P) (fun _ _ h => h) (fun _ _ h => h) fun s l hl b G hx hN => ?_).mono (fun _ h => h)
      fun _ h => ⟨_, fun _ => answer_pk .., h⟩⟩
  · refine advance S hg b hl (c := .echoDeal q) (y := .echoed ((R P).echoed (l.val + 1))) (r₀ := ((R P).links (l.val + 1)).echo (O P) (R P).deal)
      (N := fun t => (R P).deal ∈ t.echoed) trivial nofun nofun hx ((step_O S rfl (by trivial)).trans (by
      simp only [Ask.call, step, hq]; exact congrArg (next .echoed) ((F.checks D).echo _ (mem_S hl)))) trivial ?_ (b.calm l)
      (plain rfl) (List.mem_cons_self ..)
    refine List.cons_subset.2 ⟨listed (List.mem_cons.2 (.inl ?_)), b.fine l⟩
    rw [hq]
    refine congrArg (fun z => ("range-keys/deal", (R P).sid ++ (R P).dealReq ++ z)) (List.flatMap_congr fun i hi => ?_)
    exact (Honest.parties_at (fun i => if i ∈ (R P).S then headerDig (R P).O (R P).sid i ((R P).header i) else zeros 64)
      (Honest.rising_mem fair.rising hi)).trans (if_pos hi)
  · exact advance S hg b hl (c := .spares (q l)) (y := .spared ((R P).echoed (l.val + 1))) (r₀ := pack ((R P).spot (l.val + 1)))
      (N := fun t => (R P).deal ∈ t.echoed) trivial nofun nofun hx ((step_O S rfl (by trivial)).trans (by
      simp only [Ask.call, step, hq l hl]; exact congrArg (next .spared) ((F.plans D).spares _ (mem_S hl))))
      (fun j hj _ => G j (honest hj)) (b.fine l) (b.calm l) (plain rfl) hN
  · refine advance S hg b hl (c := .echoPlan q) (y := .planned ((R P).planEchoed (l.val + 1)))
      (r₀ := ((R P).links (l.val + 1)).echo (O P) (R P).planDig) (N := fun t => (R P).planDig ∈ t.echoed) trivial nofun nofun hx ((step_O S rfl (by trivial)).trans (by
      simp only [Ask.call, step, hq]; exact congrArg (next .planned) ((F.plans D).echo _ (mem_S hl)))) trivial ?_ (b.calm l)
      (plain rfl) (List.mem_cons_self ..)
    refine List.cons_subset.2 ⟨listed (List.mem_cons_of_mem _ (List.mem_cons.2 (.inl ?_))), b.fine l⟩
    rw [hq]; rfl
  · refine advance S hg b hl (c := .openKey (q l)) (y := .opened ((R P).keyOpened (l.val + 1)))
      (r₀ := pack ((R P).opening (R P).keyPlaces (l.val + 1))) (N := fun t => (R P).planDig ∈ t.echoed) trivial nofun nofun hx ((step_O S rfl (by trivial)).trans (by
      simp only [Ask.call, step, hq l hl]; exact congrArg (next .opened) ((F.keys D).opens _ (mem_S hl))))
      (fun j hj _ => G j (honest hj)) ?_ (b.calm l) (plain rfl) hN
    refine List.append_subset.2 ⟨fun e he => listed ?_, b.fine l⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
    have n1 : (R P).layout.nonces ≤ 1 := L.nonces.1.le.trans (min_le_left _ _)
    obtain rfl : v = 0 := by have : v < (R P).layout.nonces := List.mem_range.1 hv; omega
    have := (F.gathers D).digests _ L.nonce.1 (l.val + 1)
    obtain ⟨a, b, e⟩ := List.length_eq_two.1 (L.nonce.1.1.trans (by rw [f1]))
    rw [show ((R P).places.flatMap fun e => ((R P).lot e.1 e.2).cm) = zeros 128 by
      simp only [e, List.flatMap_cons, List.flatMap_nil, cm_zero S, List.append_nil, Witness.zeros_add]] at this
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.2 (.inl (congrArg (Prod.mk _) this))))
  · refine advance S hg b hl (c := .vouch q) (r := got ((R P).vouchSign (l.val + 1))) (y := .signer ((R P).signer (l.val + 1))) (N := Vouched P)
      trivial nofun nofun hx (r₀ := Nilas.formatted (label "range-keys/vouch")
      (statement (g P) (R P).pk (R P).τ)) (by
        rw [show (Local.opened ((R P).keyOpened (l.val + 1))).sid = zeros 64 from S.sid]
        simp only [Ask.call, step, hq, seed0, rnd0]; exact congrArg (next .signer) (vouch_free S hl)) trivial (b.fine l) (b.calm l)
      (fun _ => ⟨rfl, ?_⟩) (List.mem_cons_self ..)
    have := usize_big
    rw [show got ((R P).vouchSign (l.val + 1)) = zeros 4627 from rfl, Witness.zeros_len]; omega
  · have na : noteAfter P s l (.signer ((R P).signer (l.val + 1))) (.request q u.v u.ctx u.M) (.signer ((R P).signing .Echoed (l.val + 1)))
        (((R P).links (l.val + 1)).echo (O P) (R P).requestDig) = Notes.add { s.notes κ l with
          asked := update (s.notes κ l).asked 0 (some (Nilas.formatted [] [], (R P).mu)) } [(R P).requestDig]
          [("range-keys/request", (R P).planDig ++ (R P).mu ++ (R P).request)] := by
      have i0 : number ((R P).request.take 4) = 0 := index0 _
      have n0 := (Honest.nonce_at fair L (l.val + 1)).2
      rw [v0] at n0
      simp only [noteAfter, Notes.after, hq, i0, sa, show ((R P).signer (l.val + 1)).nonces = (R P).nonces (l.val + 1) from rfl, n0,
        if_true]
      rfl
    refine advance S hg b hl (c := .request q u.v u.ctx u.M) (y := .signer ((R P).signing .Echoed (l.val + 1)))
      (r₀ := ((R P).links (l.val + 1)).echo (O P) (R P).requestDig) (N := Asked P) (Nat.two_pow_pos 61) nofun nofun hx
      ((step_O S rfl (by trivial)).trans (by
        simp only [Ask.call, step, hq, stays]
        exact congrArg (fun y : Except range_keys.Abort Bytes × Signer => (Local.signer y.2, some y.1)) (W.echo _ (mem_S hl))))
      trivial ?_ ?_ (plain rfl) ?_ <;> rw [na]
    · exact List.cons_subset.2 ⟨listed (by simp), b.fine l⟩
    · exact b.calm l
    · exact ⟨hN, List.mem_cons_self .., update_self 0 _ (s.notes κ l).asked⟩
  · refine advance S hg b hl (c := .open (q l)) (y := .signer ((R P).signing .Held (l.val + 1)))
      (r₀ := pack ((R P).opening (R P).places (l.val + 1))) (N := Asked P) trivial nofun nofun hx ((step_O S rfl (by trivial)).trans (by
        simp only [Ask.call, step, hq l hl, stays]
        exact congrArg (fun y : Except range_keys.Abort Bytes × Signer => (Local.signer y.2, some y.1)) (W.opens _ (mem_S hl))))
      (fun j hj _ => ?_) (b.fine l) (b.calm l) (plain rfl) hN
    simp only [hq l hl, index0, sa]
    exact (G j (honest hj)).2.1
  · refine advance S hg b hl (c := .answer q) (y := .signer (answer (O P) (g P) (bytes q.val) ((R P).signing .Held (l.val + 1))).2)
      (N := Asked P) trivial nofun nofun hx (r₀ := pack ((R P).response (l.val + 1)))
      ((step_O S rfl (by trivial)).trans (by
        simp only [Ask.call, step, stays]
        exact Prod.ext rfl (congrArg some (by rw [hq]; exact W.answer (le_of_le_of_eq (show (0 + 1) * 2402 ≤ 227400 by norm_num) Witness.first_is.2.2.2.2.2.2.2.1.symm) _ (mem_S hl)))))
      (fun j hj _ => ?_) ?_ (b.calm l) (plain rfl) hN
    · simp only [hq, index0, sa]
      exact (G j (honest hj)).2.1
    · refine List.cons_subset.2 ⟨listed (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.2 (.inl ?_)))), b.fine l⟩
      have w : (R P).layout.width = 2 := L.nonces.2.1.trans (by rw [f1])
      have c : ∀ i a x, (commitNonce (Q P (zeros 64)) (g P).b (zeros 64) i a x).1 = zeros 64 := fun i a x => by
        have := (S.commits i a x).2 (g P).b
        rwa [commitNonce, show (O P).g = (Q P (zeros 64)).g from rfl] at this
      refine congrArg (Prod.mk _) ?_
      simp only [Layout.opened, Local.sid, show ((R P).signing .Held (l.val + 1)).session.sid = zeros 64 from S.sid, c,
        show ((R P).signing .Held (l.val + 1)).layout.width = 2 from w, List.range_succ, List.range_zero, List.nil_append,
        List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, Witness.zeros_add]

end Refine.RangeKeys.Signed
