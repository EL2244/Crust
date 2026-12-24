import Gyre.Links.Proof.HashOpen
/-! # The move test -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {g : Tables p π} {z z' : Seeds p.N π} {enc : Text p π → Bytes} {enc₀ : Links.Text p π.bare → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

variable {s : State p π} {b : Book p.N π} {r : Rec p π} {d : Desk p π} {t : Links.State p π.bare} {b₀ : Book p.N π.bare}

theorem hash_first (hK : Keeps) (hr : Good g r) {sid a D} {h : Party p → Option (Head p)} {γ : Party p → Ext Fq} (hb : r.1.batch sid = some a)
    (hw : ∀ i, ∀ k ∈ h i, ∃ u, r.1.wires sid i k.digests = some u ∧ γ i = g.1 (.deal a i u))
    (nb : ¬ (r.next g (.hash (.first sid D h))).2.bad) :
    (r.next g (.hash (.first sid D h))).1.script (g.2 (.hash (.first sid D h))) =
      some (a, ⟨D, fun i => (h i).bind fun k => (r.1.wires sid i k.digests).map (⟨·, k.sigma, γ i⟩), []⟩) := by
  obtain ⟨n, γ', e⟩ := hash_get hK hr _ nb
  have G := next_grows (g := g) hK r (.hash (.first sid D h))
  have good := next_good hK hr _ nb
  generalize r.next g (.hash (.first sid D h)) = r' at *
  have h₁ : (r'.1.sized n).batch sid = some a := G.batch hb
  have h₂ : ∀ i, ∀ k ∈ h i, (r'.1.sized n).wires sid i k.digests = r.1.wires sid i k.digests := fun i k hk => by
    obtain ⟨u, hu, -⟩ := hw i k hk; rw [hu]; exact G.wires hu
  simp only [Core.meaning, h₁, Option.bind_eq_bind, Option.bind_some] at e
  rw [if_pos fun i k hk => by obtain ⟨u, hu, -⟩ := hw i k hk; rw [h₂ i k hk, hu]; rfl] at e
  have e' := script_get.2 e
  rw [e']
  congr 3
  funext i
  rcases hi : h i with _ | k
  · rfl
  · obtain ⟨u, hu, q⟩ := hw i k hi
    have := good.gam _ _ _ e' i ⟨u, k.sigma, γ' i⟩ (by simp [hi, h₂ i k hi, hu])
    simp only [Option.bind_some, h₂ i k hi, hu, Option.map_some, q]
    exact congrArg (fun x => some (Links.Head.mk u k.sigma x)) this
theorem Twins.tested {c : Core p π} {n x y f} (T : Twins g c n x y f) {ob : Finset (Party p)} (ho : ∀ i ∈ ob, i ∈ p.C) (ks pts hl) :
    Twins g c n { x with objected := ob, keys := ks, points := pts, halted := hl } { y with objected := ob, keys := ks, points := pts, halted := hl } f :=
  ⟨T.1, T.2, T.job, T.nonce, T.face, ⟨T.same.1, T.same.2.1, T.same.2.2.1, rfl, rfl, rfl, rfl⟩, ho, T.idle, fun s M h =>
    (T.joined s M h).imp fun _ J => ⟨J.batch, J.job, J.members, J.listed, J.own, J.seen, J.said⟩⟩
theorem bad_alike' (hK : Keeps) (nb : r.2.bad) (φ : β → α × State p π) (c : Code p π β) (q) :
    Coupled (Alike g z enc enc₀) 1 0 ((lawWith (host1 g z) c (b, r)).map fun y => (φ y.1, y.2)) q :=
  lawWith_map φ c (b, r) ▸ bad_alike hK nb (φ <$> c) q
/-- The test below, once its public checks pass. -/
theorem lawR_test {y : Links.Proc p π.bare} {a D hs an} {w : Wires p π.bare} {K : Party p → Option Key} {L : Finset (Party p)}
    (hj : y.party ∉ p.C) (hw : ∀ i, (hs i).bind (·.wires y.party) = w i)
    (sg : ∀ i, ∀ k ∈ hs i, peek (lower z) b₀ (.verify i (enc₀ (.head a k)) ()))
    (ok : y.party ∈ D ∧ p.T ≤ #D ∧ hs y.party = y.own ∧ ∀ i, (hs i).elim (i ∉ D) fun k =>
      i ∈ D ∧ (a.2 i).isSome ∧ (w i).isSome ∧ k.gamma = g.1 (.deal a i k.wires))
    (hK : ∀ i, K i = (w i).bind fun u => evR g z b₀ (Links.unmask y a i u (an i)))
    (hL : ∀ i, i ∈ L ↔ K i = none ∧ ∃ u ∈ w i, ¬ u.spare ∧ ¬ (i ∈ y.objected ∧ (an i).isSome)) {pts : Party p → Rows p Fq}
    (hp : ∀ i, pts i = match K i, w i with | some k, some u => trim a.rows (g.1 (.stream k a i y.party)) + u.item | _, _ => 0) :
    lawR g z (Links.test enc₀ y a D hs (fun _ => some ()) an) b₀ = if L.Nonempty then
      .pure (({ sigs := fun i => if i ∈ L then some () else none }, { y with objected := y.objected ∪ L }),
        { b₀ with signed := added y.party p.N (· ∈ L) (fun i => enc₀ (.objection i)) b₀.signed })
    else .pure (({}, if ∀ i ∈ D, (K i).isSome ∧ ∀ k ∈ hs i, ∑ e, point y.party ^ e.val • k.sigma e = total k.gamma (pts i)
      then { y with keys := K, points := pts, script := some ⟨D, hs, []⟩ } else { y with keys := K, halted := true }), b₀) := by
  unfold Links.test
  simp only [hw]
  rw [lawR, lawWith_seq, ← lawR, lawR_calm (o := false) (.each fun _ => .elim (.pure _) fun _ => calm_signedByR ..), PMF.pure_bind,
    if_neg (by
      rintro ⟨i, hi⟩; refine hi ?_
      rw [evR_each]; dsimp only
      rcases e : hs i with _ | k
      · trivial
      · exact (evR_signedBy (g := g) i _ (some ())).mpr ⟨rfl, sg i k e⟩),
    lawWith_seq, ← lawR, lawR_calm (o := false) (.each fun _ => .elim (.pure _) fun _ => (calm_askR _).bind fun _ => .pure _), PMF.pure_bind,
    if_neg (not_not.2 ⟨ok.1, ok.2.1, ok.2.2.1, fun i => by
      have := ok.2.2.2 i
      rw [evR_each]; dsimp only
      rcases e : hs i with _ | k <;> rw [e] at this <;> exact this⟩),
    lawWith_seq, ← lawR, lawR_calm (o := true) (.each fun _ => .elim (.pure _) fun _ => calm_unmaskR ..), PMF.pure_bind]
  have eK : evR g z b₀ (each p.N fun i => (w i).elim (pure none) fun u => Links.unmask y a i u (an i)) = K := by
    rw [evR_each]; funext i; rw [hK]; cases w i <;> rfl
  have key : ∀ inst, @Finset.filter (Party p) (fun i => K i = none ∧ ∃ u ∈ w i, ¬ u.spare ∧ ¬ (i ∈ y.objected ∧ (an i).isSome)) inst univ = L :=
    fun _ => Finset.ext fun i => by rw [hL, mem_filter]; simp only [mem_univ, true_and]
  simp only [eK, key]
  split_ifs with late
  · rw [lawWith_seq, ← lawR]
    erw [lawR_signs hj p.N (· ∈ L) fun i => enc₀ (.objection i)]
    exact PMF.pure_bind _ _
  all_goals
    rw [lawWith_seq, ← lawR, lawR_calm (o := false) (.each fun i => by split; exacts [.map _ (calm_askR _), .pure _]), PMF.pure_bind]
    generalize hg : evR g z b₀ (each p.N _) = pts'
    obtain rfl : pts = pts' := by
      rw [← hg, evR_each]; funext i; rw [hp]; rcases K i with _ | k <;> rcases w i with _ | u <;> rfl
    first | exact congrArg (fun v => PMF.pure ((_, v), b₀)) (if_pos ‹_›) | exact congrArg (fun v => PMF.pure ((_, v), b₀)) (if_neg ‹_›)
theorem lawR_halt (y : Links.Proc p π.bare) (a) : lawR g z (Links.test enc₀ y a ∅ (fun _ => none) (fun _ => none) fun _ => none) b₀ =
    .pure (({}, { y with halted := true }), b₀) := by
  unfold Links.test
  simp only [Option.elim_none, each_pure, pure_bind, not_true, exists_false, if_false, notMem_empty, false_and, not_false_eq_true, if_true]
  rfl
theorem mirrors_test (F : Fine z z' enc enc₀) (n D h w σ an) : Mirrors g z z' enc enc₀ Γ H E (.test n D h w σ an) := by
  rintro s ⟨b, r₀⟩ d₀ t b₀ h₀
  refine enter h₀ (by simp) (by simp) (by simp) fun x y f sid M a hx hy hf T₀ hb J₀ => ?_
  have stay : Coupled (Alike g z enc enc₀) 1 0 (PMF.pure ((({} : Sent p π), s), b, r₀)) (PMF.pure (({}, d₀), t, b₀)) := Coupled.pure (.inr ⟨rfl, h₀⟩)
  obtain ⟨sp, hm, -⟩ := J₀.members
  obtain ⟨a₁, M₀⟩ := a
  obtain rfl : a₁ = y.job := J₀.job
  have hseen : y.script.isSome = x.seen.isSome := by rcases J₀.seen with ⟨e, e'⟩ | ⟨_, _, e, e', -⟩ <;> simp [e, e']
  simp only [step, act, Move.proc, T₀.same.2.2.2.2.2.2, hseen] at hx hy hf T₀ ⊢
  split_ifs with idle
  · exact stay
  have hd := fun D h σ an => drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .test n D h σ an) hy hm
  simp only [Links.step, Links.Move.proc, T₀.same.2.2.2.2.2.2, hseen, idle, if_false] at hd
  rcases x with ⟨j, job, nonce, spare, batch, out, own, fresh, objected, keys, points, seen, halted, said⟩
  rcases y with ⟨j', job', spare', members, out', own', fresh', objected', keys', points', script, halted', said'⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : spare = spare' ∧ out = out' ∧ fresh = fresh' ∧ objected = objected' ∧ keys = keys' ∧
      points = points' ∧ halted = halted' := by
    obtain ⟨a, b, c, d, e, f, g⟩ := T₀.same; exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm, g.symm⟩
  obtain ⟨rfl, rfl, rfl⟩ : j = j' ∧ seen = none ∧ script = none := ⟨T₀.party.symm, by simpa using (not_or.1 idle).2, by
    simpa [(not_or.1 idle).2] using hseen⟩
  rcases f with ⟨fj, fjob, hello, fb, fo, fV⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : j = fj ∧ job = fjob ∧ (nonce, spare.1) = hello ∧ batch = fb ∧ own.map (·.1) = fo := by
    simpa only [eq_comm] using T₀.face
  have hn := (List.getElem?_eq_some_iff.1 hy).1
  have hc₀ : ({ d₀ with core := r₀.1 } : Desk p π) = d₀ := by cases d₀; cases h₀.core; rfl
  unfold test
  rw [law1, lawWith_map, lawWith_seq, ← law1, law1_calm (o := false) (calm_signed ..), ev_signed, PMF.pure_bind, law2_bind,
    law2_own F (calm_signed ..) h₀.books h₀.core, ev_signed, PMF.pure_bind, hc₀]
  dsimp only
  split_ifs with sg
  swap
  · refine (PMF.pure_map _ _).symm ▸ ?_
    rw [set_same hx]; exact stay
  have honest : ∀ i ∉ p.C, ∀ k ∈ h i, Signed g z enc₀ r₀.1 b₀.signed i (.head sid k) := fun i hi k hk => by
    obtain ⟨_, -, q⟩ := sg i k hk; exact h₀.books.honest F.inj hi q
  rw [lawWith_seq, ← law1, law1_calm (o := false) (calm_opened ..), PMF.pure_bind, law2_bind,
    law2_own F (calm_opened ..) h₀.books h₀.core, PMF.pure_bind]
  have post := opened_post (g := g) (z := z) (b := b) (D := D) (M := M) (w := w) F.keeps h₀.good T₀.honest J₀.batch
    (h := h) fun i hi k hk => by obtain ⟨_, _, -, e, -⟩ := honest i hi k hk; rw [e]; rfl
  have hh := h₀.ev F.keeps (calm_opened (o := false) j sid M D h w)
  have G := (ev_good (g := g) (z := z) b F.keeps (opened j sid M D h w) (r := r₀)).1
  generalize ev g z b (opened j sid M D h w) r₀ = u at post hh G ⊢
  obtain ⟨⟨ok, γ⟩, r⟩ := u
  dsimp only at post hh G ⊢
  by_cases nb : r.2.bad
  · exact bad_alike' F.keeps nb (fun y : Sent p π × Proc p π => (y.1, { s with procs := s.procs.set n y.2 })) _ _
  have hr := hh nb
  have T := T₀.mono G
  have J := J₀.mono G
  replace honest := fun i hi k hk => (honest i hi k hk).mono G fun _ q => q
  replace hf : ({ d₀ with core := r.1 } : Desk p π).faces[n]? = some _ := hf
  clear hh stay hc₀ h₀ J₀ G
  generalize ({ d₀ with core := r.1 } : Desk p π) = d at hr hf ⊢
  split_ifs with pass
  swap
  · rw [law2_bind, law2_move, hd, lawR, lawWith_map, ← lawR, lawR_halt, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    refine (PMF.pure_map _ _).symm ▸ alike_pure fun _ => ⟨rfl, ?_⟩
    have := hr.set hx (T.tested T.objected keys points true)
    rwa [set_same hf] at this
  obtain ⟨⟨hD, hT, hall⟩, hw⟩ := post nb pass.1
  obtain ⟨h₁, w₁, e₁, e₂, e₃, -⟩ := J.own
  dsimp only at e₁ e₂ e₃
  subst e₁ e₂
  have hs := hr.short
  have hc : ({ d with core := r.1 } : Desk p π) = d := by cases d; cases hr.core; rfl
  have tr : ∀ i, ∀ k ∈ h i, ∃ u, ((h i).bind fun k => (r.1.wires sid i k.digests).map fun u => (⟨u, k.sigma, γ i⟩ : Links.Head p π.bare)) =
      some ⟨u, k.sigma, g.1 (.deal (job', M₀) i u)⟩ ∧ r.1.wires sid i k.digests = some u ∧ u j = w i := fun i k hk => by
    obtain ⟨u, a, b, c⟩ := hw i k hk
    exact ⟨u, by rw [Option.mem_def.1 hk, Option.bind_some, a, b]; rfl, a, c⟩
  have fair : ∀ i ∉ p.C, ∀ k ∈ h i, ∀ u, r.1.wires sid i k.digests = some u → Fair g z (job', M₀) i u ∧
      (i, enc₀ (.head (job', M₀) ⟨u, k.sigma, g.1 (.deal (job', M₀) i u)⟩)) ∈ b₀.signed := fun i hi k hk u hu => by
    obtain ⟨a', u', a, b, c⟩ := honest i hi k hk
    rw [J.batch] at a; cases a; rw [hu] at b; cases b; exact c
  obtain ⟨K, hK⟩ : ∃ K : Party p → Option Key, ∀ i, K i = (w i).bind fun u => unmasked g z
    ⟨j, job, nonce, spare, batch, out, some (h₁, w₁), fresh, objected, keys, points, none, halted, said⟩ (job', M₀) i u (an i) := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL'⟩ : ∃ L : Finset (Party p), ∀ i, i ∈ L ↔ K i = none ∧ ∃ u ∈ w i, ¬ u.spare ∧ ¬ (i ∈ objected ∧ (an i).isSome) :=
    ⟨univ.filter _, fun i => mem_filter.trans (and_iff_right (mem_univ i))⟩
  have key : ∀ inst, @Finset.filter (Party p) (fun i => K i = none ∧ ∃ u ∈ w i, ¬ u.spare ∧ ¬ (i ∈ objected ∧ (an i).isSome)) inst univ = L :=
    fun _ => Finset.ext fun i => by rw [hL', mem_filter]; simp only [mem_univ, true_and]
  rw [lawWith_seq, ← law1, law1_calm (o := true) (.each fun _ => .elim (.pure _) fun _ => calm_unmask ..),
    ev_each b (v := K) fun i => by rw [hK]; rcases w i with _ | u; exacts [rfl, ev_unmask hs J.batch ..], PMF.pure_bind]
  simp only [key]
  have hLC : ∀ i ∈ L, i ∈ p.C := fun i hi => by
    by_contra hc
    obtain ⟨a, u, hu, -⟩ := (hL' i).1 hi
    have := hall i
    rcases e : h i with _ | k <;> rw [e] at this
    · rw [this.2] at hu; cases hu
    · obtain ⟨v, -, q₁, q₂⟩ := tr i k e
      rw [hK, Option.mem_def.1 hu] at a
      exact unmasked_fair hc T.honest (fun q => hc (T.objected i q)) (fair i hc k e v q₁).1 (q₂.trans hu) a
  obtain ⟨pts, hp⟩ : ∃ pts : Party p → Rows p Fq, ∀ i, pts i = match K i, w i with
    | some k, some u => trim (Links.Batch.rows (job', M₀)) (g.1 (.stream k (job', M₀) i j)) + u.item | _, _ => 0 := ⟨_, fun _ => rfl⟩
  rw [law2_bind, law2_get, PMF.pure_bind, law2_bind, law2_move]
  dsimp only
  erw [hd]
  rw [hr.core, lawR, lawWith_map, ← lawR]
  erw [lawR_test (w := w) (K := K) (L := L) (pts := pts) T.honest (fun i => ?wire) (fun i k hk => ?signed) ⟨hD, hT, ?own, fun i => ?ok⟩
    (fun i => by rw [hK]; exact congrArg _ (funext fun u => (evR_unmask T ..).symm)) hL' hp]
  case wire =>
    have := hall i
    rcases e : h i with _ | k <;> rw [e] at this
    · exact this.2.symm
    · obtain ⟨v, q₀, -, q₂⟩ := tr i k e; rw [← e, q₀]; exact q₂
  case signed =>
    obtain ⟨k', e, -⟩ := Option.bind_eq_some_iff.1 hk
    obtain ⟨v, q₀, q₁, -⟩ := tr i k' e
    obtain ⟨_, -, q⟩ := sg i k' e
    rw [q₀] at hk; cases hk
    exact hr.books.passes q fun hi => (fair i hi k' e v q₁).2
  case own =>
    obtain ⟨v, q₀, q₁, -⟩ := tr j h₁ pass.2
    rw [e₃] at q₁; cases q₁; exact q₀
  case ok =>
    have := hall i
    rcases e : h i with _ | k <;> rw [e] at this
    · exact this.1
    · obtain ⟨v, q₀, -⟩ := tr i k e; rw [← e, q₀]; exact ⟨this.1, (J.listed i).trans this.2.1, this.2.2, rfl⟩
  by_cases late : L.Nonempty
  · simp only [late, if_true]
    rw [PMF.pure_map, PMF.pure_map, PMF.pure_bind, law2_bind, lawWith_seq, ← law1]
    have e₁ := law1_signs (g := g) (z := z) (b := b) (r := r) T.honest p.N (· ∈ L) fun i => enc (.objection i)
    have e₂ := law2_signs (g := g) (Γ := Γ) (H := H) (E := E) (d := d) F T.honest p.N (· ∈ L) (fun i => enc (.objection i))
    have hiff : ∀ i, (if i ∈ L then some () else none : Option π.bare.sig.Sig).isSome = true ↔ i ∈ L := fun i => by
      by_cases q : i ∈ L
      · rw [if_pos q]; exact ⟨fun _ => q, fun _ => rfl⟩
      · rw [if_neg q]; exact ⟨fun h => absurd h (by simp), fun h => absurd h q⟩
    simp only [hiff]
    erw [e₁, e₂]
    rw [PMF.bind_map, PMF.bind_map, PMF.map_bind]
    refine ((Coupled.refl _).bind fun σ _ e => ?_).mono (fun _ _ q => q) (one_mul 1).le (add_zero 0).le
    subst e
    simp only [Function.comp_apply]
    rw [law2_bind, law2_status (List.getElem?_set_self hn), PMF.pure_bind]
    refine (PMF.pure_map _ _).symm ▸ alike_pure fun _ => ⟨rfl, ?_⟩
    have B := hr.books
    have := (hr.rebook (a := { b with signed := added j p.N (· ∈ L) (fun i => enc (.objection i)) b.signed })
      (a' := { d.book with signed := added j p.N (· ∈ L) (fun i => enc (.objection i)) d.book.signed })
      (a₀ := { b₀ with signed := added j p.N (· ∈ L) (fun i => enc₀ (.objection i)) b₀.signed })
      ⟨B.1, by show added _ _ _ _ _ = added _ _ _ _ _; rw [B.2], B.3, B.4, fun y hy => by
        rcases mem_added.1 hy with hy | ⟨i, hi, rfl⟩
        · exact (B.texts y hy).imp fun _ q => ⟨q.1, q.2.mono (.refl _) fun _ q => mem_added.2 (.inl q)⟩
        · exact ⟨.objection i, rfl, hLC i hi, mem_added.2 (.inr ⟨i, hi, rfl⟩)⟩⟩).set hx
      (T.tested (ob := objected ∪ L) (fun i hi => (mem_union.1 hi).elim (T.objected i) (hLC i)) keys points halted)
    rwa [set_same hf] at this
  simp only [late, if_false]
  rw [PMF.pure_map, PMF.pure_map, PMF.pure_bind, law2_bind, lawWith_seq, ← law1,
    law1_calm (o := false) (.each fun i => by split; exacts [.map _ calm_ask, .pure _]),
    ev_each b (v := pts) fun i => by
      rw [hp, rows_eq (c := r.1) (a := (job', M₀)) T.job J.listed]
      rcases K i with _ | k <;> rcases w i with _ | u <;> try rfl
      exact (ev_map b _ _ _).trans (by erw [ev_quiet b hs rfl, val_stream J.batch]), PMF.pure_bind]
  dsimp only
  have nil : (each p.N fun i => if (none : Option π.bare.sig.Sig).isSome then use (.sign j (enc (.objection i))) else pure none : Code p π _) =
      pure fun _ => none := (congrArg (each p.N) (funext fun _ => if_neg (by simp))).trans (each_pure _)
  erw [nil]
  rw [show law2 g z enc₀ Γ H E (own z' (pure fun _ : Party p => (none : Option π.sig.Sig))) d = fun w => .pure ((fun _ => none, d), w) from rfl, PMF.pure_bind]
  have cond : (∀ i ∈ D, (K i).isSome ∧ ∀ k ∈ (h i).bind fun k => (r.1.wires sid i k.digests).map fun u => (⟨u, k.sigma, γ i⟩ : Links.Head p π.bare),
      ∑ e, point j ^ e.val • k.sigma e = total k.gamma (pts i)) ↔
      ∀ i ∈ D, (K i).isSome ∧ ∀ k ∈ h i, ∑ e, point j ^ e.val • k.sigma e = total (γ i) (pts i) :=
    forall₂_congr fun i _ => and_congr_right fun _ => by
      rcases e : h i with _ | k
      · simp
      · obtain ⟨u, a, -⟩ := hw i k e; simp [a]
  simp only [cond]
  split_ifs with fit
  · rw [← law1, law1_go, PMF.pure_map, law2_bind, law2_status (List.getElem?_set_self hn), PMF.pure_bind]
    simp only [Option.isSome_some, if_true]
    rw [law2_bind, law2_hash F hr.books hr.core, PMF.pure_bind, law2_bind, law2_setFace, PMF.pure_bind]
    refine alike_pure fun nb₂ => ⟨rfl, ?_⟩
    have G₂ := next_grows (g := g) F.keeps r (.hash (.first sid D h))
    have e := hash_first F.keeps hr.good J.batch (fun i k hk => (hw i k hk).imp fun _ q => ⟨q.1, q.2.1⟩) nb₂
    have T₂ := (T.mono G₂).tested T.objected K pts halted
    have J₂ := J.mono G₂
    refine (hr.hash F.keeps _ nb₂).set hx ⟨T₂.1, T₂.2, T₂.job, T₂.nonce, T₂.face, T₂.same, T₂.objected, fun q => ?_, fun s' M' q => ?_⟩
    · rw [show batch = _ from hb] at q; cases q
    · cases hb.symm.trans q
      exact ⟨_, J₂.batch, J₂.job, J₂.members, J₂.listed, J₂.own, .inr ⟨_, _, rfl, rfl, e, rfl, rfl, rfl⟩, J₂.said⟩
  · rw [law2_bind, law2_status (List.getElem?_set_self hn), PMF.pure_bind]
    refine (PMF.pure_map _ _).symm ▸ alike_pure fun _ => ⟨rfl, ?_⟩
    have := hr.set hx (T.tested T.objected K points true)
    rwa [set_same hf] at this
end Gyre.Links.Hashed
