import Refine.Freshet.Proof.Carry.Vouch.Serve
/-! # The vouch -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open _root_.Freshet
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y}
namespace Vouch
open Frame
variable {g : Group} {s : State Y} {t : Kept Y} {m : Dealing.State Y.G} {R : Fresh Y} {req : Slice U8} {columns : Refine.RangeKeys.Strings}

/-- Only an opened state offers the call. -/
theorem offered {z x : Local} (h : Lifts T a g κ l t m z x) : (∃ z' x', z = .opened z' ∧ x = .opened x' ∧ OpenedRel T g κ l t m z' x') ∨
    (∀ u, x ≠ .greeted u) ∧ (∀ u, z ≠ .greeted u) ∧ (∀ O, under g κ l R O x (.vouch req columns) = (x, none)) ∧
      serves g κ l R t z (.vouch req columns) = pure (plainly (z, none) t) := by
  cases z <;> cases x <;> first | exact h.elim | exact .inl ⟨_, _, rfl, rfl, h⟩ | exact .inr ⟨nofun, nofun, fun _ => rfl, rfl⟩
theorem after_same {n : Notes Y} {got x y r} (h : ∀ u, x ≠ .greeted u) : n.after g l R got x (.vouch req columns) y r = n := by
  cases x <;> first | exact absurd rfl (h _) | rfl
theorem closed_quiet {p p' : Proc} {r : Told} (h : p'.read = p.read ∨ p'.read = .gone) :
    closed g T a s κ l (.vouch req columns) R p p' r = (none, moved g T a s κ l (.vouch req columns) R p p' r) := by
  unfold closed
  dsimp only
  split <;> simp_all
end Vouch
open Vouch Frame

theorem follows_vouch (req columns) : Follows T a k (.ask κ l (.vouch req columns)) := by
  refine follows_ask trivial fun s t m grp h hg hl _ => ⟨id, PMF.map_id _, fun R p' r good' e snd v hv => ?_⟩
  dsimp only [id] at hv ⊢
  have quiet {w : Local} (hx : ∀ u, (s.hall.proc κ l).read ≠ .greeted u) (hz : ∀ u, t.hall.proc κ l ≠ .greeted u)
      (c : p'.read = (s.hall.proc κ l).read ∨ p'.read = .gone) (L : Lifts T a (groupOf Y a grp) κ l t m w p'.read) (hr : signedOf r = none) :
      (none : More Y) = (closed (groupOf Y a grp) T a s κ l (.vouch req columns) R (s.hall.proc κ l) p' r).1 ∧
      Rel T a k (closed (groupOf Y a grp) T a s κ l (.vouch req columns) R (s.hall.proc κ l) p' r).2
        (relayed (groupOf Y a grp) κ l R t (t.hall.proc κ l) (.vouch req columns) (plainly (w, r) t)) m :=
    ⟨by rw [closed_quiet c], rel_quiet (c := .vouch req columns) h hg hl trivial good' rfl (after_same hx) ((relayed_notes _ _).trans (after_same hz))
      (by rw [closed_quiet c]; exact ⟨rfl, rfl, rfl⟩) L fun b hb => by rw [show signedOf (plainly (Y := Y) (w, r) t).2.1 = none from hr] at hb; cases hb⟩
  rcases offered (R := R) (req := req) (columns := columns) (lifts h hg κ hl) with ⟨z, x, hz, hx, rel⟩ | ⟨hx, hz, e1, e2⟩
  swap
  · rw [e1] at e
    obtain ⟨ep, rfl⟩ := Prod.mk.inj e
    rw [e2, below_pure, PMF.mem_support_pure_iff] at hv
    subst hv
    exact .inr ⟨rfl, quiet hx hz (.inl ep) (ep ▸ lifts h hg κ hl) rfl⟩
  have ok : x.Ok (groupOf Y a grp) := by
    have := good h hg κ l
    cases hp : s.hall.proc κ l <;> rw [hp] at this hx <;> cases hx
    exact this.2.1
  have gen := (closed_sound snd).2.1
  rw [hx, h.notes] at gen
  have nx : ∀ u, (s.hall.proc κ l).read ≠ .greeted u := by rw [hx]; nofun
  have nz : ∀ u, t.hall.proc κ l ≠ .greeted u := by rw [hz]; nofun
  rw [hx] at e
  rw [show serves (groupOf Y a grp) κ l R t (t.hall.proc κ l) (.vouch req columns) =
    vouches (groupOf Y a grp) κ l R t z (.vouch req columns) (bytes req.val) (owned columns.val) by rw [hz]; rfl] at hv
  rcases served (a := a) (k := k) (R := R) h.ok rfl rfl hl (facts h hg κ) h.notes rel ok gen with
    ⟨err, e1, e2⟩ | e2 | ⟨τ, u, w, keys, rows, ks, tb, rs, V, e1, e2, one, sub, mem, voter⟩ <;> rw [e2, PMF.mem_support_pure_iff] at hv <;> subst hv
  · rw [e1] at e ⊢
    obtain ⟨ep, rfl⟩ := Prod.mk.inj e
    exact .inr ⟨rfl, quiet nx nz (.inr ep) (by rw [ep]; trivial) rfl⟩
  · exact .inl (.inr trivial)
  rw [e1] at e ⊢
  obtain ⟨ep, er⟩ := Prod.mk.inj e
  dsimp only
  rw [← er]
  have hc : closed (groupOf Y a grp) T a s κ l (.vouch req columns) R (s.hall.proc κ l) p' r = (none,
      { moved (groupOf Y a grp) T a s κ l (.vouch req columns) R (s.hall.proc κ l) p' r with
        vouched := (τ.tab ++ τ.terms.bytes) :: s.vouched
        sound := (moved (groupOf Y a grp) T a s κ l (.vouch req columns) R (s.hall.proc κ l) p' r).sound ∧ Sole s κ τ }) := by
    simp only [closed, hx, ep]
  have kept : KeptAt κ l t (keptAfter t κ l keys (τ.tab ++ τ.terms.bytes) rows) := ⟨rfl, h.running, List.subset_cons_self _ _, id,
    fun _ _ n => ⟨rfl, rfl, rfl, rfl, update_away _ _ n, update_away _ _ n, rfl⟩⟩
  have model : ModelAt κ l m { m.put κ l { m.proc κ l with keys := ks, table := some tb, rows := rs } with vouched := V } :=
    { at_put ks (some tb) rs with vouched := sub }
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := rel.plan
  refine .inr ⟨rfl, by rw [hc], ?_⟩
  have K := stays_after (c := .vouch req columns) (R := R) (R' := R) (p' := p') (r := r)
    (v := (.voter τ w, r, none, 0, keptAfter t κ l keys (τ.tab ++ τ.terms.bytes) rows)) h hg hl trivial kept model
  have fin := rel_after (c := .vouch req columns) (R' := R)
    (v := (.voter τ w, r, none, 0, keptAfter t κ l keys (τ.tab ++ τ.terms.bytes) rows)) h hg hl trivial good' snd kept model
  dsimp only at K fin
  generalize ht : relayed (groupOf Y a grp) κ l R t (t.hall.proc κ l) _ _ = t' at K fin ⊢
  have note : t'.notes κ l = t.notes κ l := ht ▸ (relayed_notes _ _).trans (after_same nz)
  have L := voter t' (ht ▸ update_at _ _) (ht ▸ update_at _ _) (ht ▸ List.mem_cons_self) (ht ▸ rfl)
  have q := put_proc (m := m) (κ := κ) (l := l) { m.proc κ l with keys := ks, table := some tb, rows := rs }
  refine fin ?_ ?_ ?_ ?_ ?_
  · rw [note, ← h.notes]; exact (after_same nx).symm
  · rw [ep]; exact ⟨rfl, L⟩
  · refine ⟨K.named (by rw [note]) (by rw [note]), K.links (by rw [note]) (by rw [note]) (ht ▸ rfl), K.out (ht ▸ rfl),
      K.passes (by rw [note]) (by rw [hc]; rfl), K.echoed (by rw [note]) (note ▸ List.Subset.refl _) (by rw [note]) (by rw [note]),
      K.decided (by rw [note]) (.inl (by rw [note])) (note ▸ List.Subset.refl _) (by rw [note]; exact fun _ e _ => e) (by rw [note]) (by rw [note])
        (congrArg (·.deal) q) (congrArg (·.plan) q),
      K.columns (by rw [note]) (by rw [hc]; rfl) (ht ▸ rfl) (ht ▸ rfl) (.inl (congrArg (·.got) q)) fun j => ?_,
      K.finals (congrArg (·.v3) q) (.inr h1), fun n => ?_, K.votes (congrArg (·.v1) q) (ht ▸ rfl) K.news⟩
    · by_cases c : j = l
      · subst c; exact congrArg (·.inbox j) q
      · exact congrArg (·.inbox l) (put_away _ fun n => c (Prod.mk.inj n).2)
    · cases (congrArg (·.table) q).symm.trans n
  · rw [er]
    rintro _ ⟨⟩ -
    exact .inr (.inl ⟨_, L.table.2.2.2.2, rfl, by simp only [vouchBody, List.append_assoc]; rfl⟩)
  · have tv : t'.vouched = (κ, l, τ.tab ++ τ.terms.bytes) :: t.vouched := ht ▸ rfl
    have top : (τ.tab ++ τ.terms.bytes).take 64 = τ.tab := List.take_left' L.table.2.2.1
    refine ⟨by rw [hc, tv, List.map_cons, ← h.vouched.1], fun e he e' he' c => ?_, fun e he => ?_⟩ <;> rw [tv, List.mem_cons] at *
    · rcases he with rfl | he <;> rcases he' with rfl | he'
      · rfl
      · exact (one _ he' (c.symm.trans top)).symm
      · exact one _ he (c.trans top)
      · exact h.vouched.2.1 _ he _ he' c
    · rcases he with rfl | he
      · have tk : t'.keys κ l = keys := ht ▸ update_at _ _
        have fx : List.ofFn (fix 64 τ.tab) = τ.tab := ofFn_fix _ _ L.table.2.2.1
        refine ⟨hl, ⟨fix 64 τ.tab, by rw [fx, ← L.table.2.2.2.1], fun c => by rw [fx, tk]; exact mem c⟩, fun n => ?_⟩
        cases (congrArg (·.table) q).symm.trans n
      · exact K.other e he fun c => h.unvouched e he (by rw [(Prod.mk.inj c).1, (Prod.mk.inj c).2]; exact h1)

end Refine.Freshet.Whole
