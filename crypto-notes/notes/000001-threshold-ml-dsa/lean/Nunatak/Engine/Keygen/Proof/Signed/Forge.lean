import Nunatak.Engine.Keygen.Proof.Signed.Strip
/-! # A forged message is a forgery -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
open Bind (Sent helloOf OProg Tidy third_facts Lock)
variable {G : FieldQ} {κ : Kem} {Γ : Scheme} {Yb Y α β σ τ : Type} {L : ℕ}

section General
variable {Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
/-- Two hosts answer in step until the second reaches a state in which its event is won for good, or the first a state in which
its event is lost for good. If the first event fails in related states, it is at most as likely as the second. -/
theorem until_won {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} {Near : σ → τ → Prop}
    {Won : τ → Prop} {Lost : σ → Prop} {E : α → σ → Prop} {E' : α → τ → Prop}
    (step : ∀ x s t, Near s t → Lock (fun y y' => y.1 = y'.1 ∧ Near y.2 y'.2 ∨ Won y'.2 ∨ Lost y.2) (h x s) (h' x t))
    (keep : ∀ x t, Won t → Leaves (fun y => Won y.2) (h' x t)) (won : ∀ a t, Won t → E' a t) (near : ∀ a s t, Near s t → ¬ E a s)
    (stay : ∀ x s, Lost s → Leaves (fun y => Lost y.2) (h x s)) (lost : ∀ a s, Lost s → ¬ E a s)
    (p : Prog Q R α) {s : σ} {t : τ} (n : Near s t) :
    ((fun y => E y.1 y.2) <$> p.serve h s).Below ((fun y => E' y.1 y.2) <$> p.serve h' t) := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => exact Prog.Below.pure fun e => absurd e (near a s t n)
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, map_bind]
    exact Prog.Below.right _ fun b => ih b n
  | hc x k ih =>
    simp only [serve_seq, serve_call, map_bind]
    refine (step x s t n).le ?_
    rintro ⟨r, s'⟩ ⟨r', t'⟩ (⟨rfl, n'⟩ | w | w)
    · exact ih r n'
    · exact (below_true _).trans (below_of_leaves.1 (leaves_map _ (leaves_mono (leaves_serve keep _ w) fun y hy => won _ _ hy)))
    · exact (below_of_leaves.2 (leaves_map _ (leaves_mono (leaves_serve stay _ w) fun y hy => lost _ _ hy))).trans (false_below _)
theorem closed_aside (ν : (z : Z) → PMF (V z)) (q : Prog Z V Prop) :
    Env.closed.Pr (aside ν (q.via fun z => call (R := Two (fun _ : Empty => Unit) V) (.inr z))) = (Env.random ν).Pr q := by
  have key (g : Empty → Unit → PMF (Unit × Unit)) (T : Tab V) :
      (lawWith g ((q.via fun z => call (R := Two (fun _ : Empty => Unit) V) (.inr z)).serve (keeps ν) T) ()).map Prod.fst =
        lawWith (ro ν) q T := by
    induction q using Prog.induction_do generalizing T with
    | hp a => exact PMF.pure_map _ _
    | hs β l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, PMF.map_bind, ih]
    | hc x k ih =>
      simp only [via_bind, via_call, serve_seq, serve_call, lawWith_call_seq, keeps]
      rcases e : T x with _ | v
      · simp only [ro_none ν e, bind_map_left, lawWith_sample_seq, PMF.map_bind, PMF.bind_map]
        exact congrArg _ (funext fun v => ih v _)
      · simp only [ro_some ν e, pure_bind, PMF.pure_bind]
        exact ih v _
  rw [Env.Pr, Env.Pr, aside, Env.law_map]
  congr 2
  exact (congrArg (PMF.map Prod.fst) ((PMF.pure_bind (α := Unit) () _).trans (key Env.closed.answer fun _ => none))).trans
    (PMF.pure_bind (α := Tab V) (fun _ => none) fun s => (lawWith (ro ν) q s).map Prod.fst).symm
end General

variable {c : Party} {code : Party → Said κ → Bytes} {pk : Party → Γ.PK}
theorem Next.forged {s s' : List (Run G κ Γ Y)} {m} (h : Next c code pk s m s') {r' x f} (hr : r' ∈ s') (e : r'.note.forged x = some f) :
    (∃ r ∈ s, r.note.forged x = some f) ∨
      m = none ∧ x ≠ c ∧ Valid (pk (third x c)) (code (third x c) f.1) f.2 ∧ ¬ Spoke c s (third x c) f.1 := by
  cases h with
  | still | other => exact .inl ⟨r', hr, e⟩
  | start ρ w =>
    refine (List.mem_append.1 hr).elim (fun a => .inl ⟨r', a, e⟩) fun a => ?_
    rw [List.mem_singleton.1 a] at e
    cases e
  | @opens k r i e' | @abroad k r _ _ _ _ e' => exact .inl ((List.mem_or_eq_of_mem_set hr).elim (⟨r', ·, e⟩) fun a => ⟨r, List.mem_of_getElem? e', by rwa [a] at e⟩)
  | @deliver k r i bad peer ik d msg y g e' hi =>
    refine (List.mem_or_eq_of_mem_set hr).elim (fun a => .inl ⟨r', a, e⟩) fun a => ?_
    subst a
    have e : (if _ then _ else _ : Party → Option (Said κ × Γ.Sig)) x = some f := e
    split at e
    swap
    · exact .inl ⟨r, List.mem_of_getElem? e', e⟩
    next ok =>
    by_cases z : x = i
    swap
    · exact .inl ⟨r, List.mem_of_getElem? e', (update_of_ne z _ _).symm.trans e⟩
    subst z
    obtain rfl : msg = some f := (update_self x msg r.note.forged).symm.trans e
    obtain ⟨_, ⟨⟩, -, -, v⟩ := id ok.1.2
    refine .inr ⟨if_neg (by rw [ok.1.1]; decide), hi, v, fun ⟨u, hu, a⟩ => source_none ?_ u hu a⟩
    have := ok.2
    rwa [srcOf, if_pos ok.1] at this
/-- The digest was signed abroad. -/
def Away (s : List (Run G κ Γ Y)) (g : Str64) : Prop := ∃ r ∈ s, ∃ x ∈ r.note.abroad, x.2 = g
theorem Next.away {s s' : List (Run G κ Γ Y)} {m} (h : Next c code pk s m s') {g} : Away s g → Away s' g := by
  rintro ⟨u, hu, x⟩
  cases h with
  | still | other => exact ⟨u, hu, x⟩
  | start => exact ⟨u, List.mem_append_left _ hu, x⟩
  | deliver _ _ _ _ _ _ _ e | opens i e =>
    rcases mem_set_of e hu with a | ⟨rfl, a⟩
    exacts [⟨u, a, x⟩, ⟨_, a, x⟩]
  | abroad _ _ _ _ e =>
    rcases mem_set_of e hu with a | ⟨rfl, a⟩
    exacts [⟨u, a, x⟩, ⟨_, a, x.imp fun _ z => ⟨List.mem_cons_of_mem _ z.1, z.2⟩⟩]
theorem Next.signed {s s' : List (Run G κ Γ Y)} {i b} (h : Next c code pk s (some (i, b)) s') :
    i ≠ c ∧ (b ∉ Set.range (code i) ∨ ∃ w, (Spoke c s' i w ∨ Away s' w.1) ∧ b = code i w) := by
  generalize e : some (i, b) = m at h
  cases h with
  | still | start | opens => cases e
  | other i' m hi hm => cases e; exact ⟨hi, .inl hm⟩
  | abroad i' x cts g e' hi =>
    cases e
    exact ⟨hi, .inr ⟨_, .inr ⟨_, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e').1), _,
      List.mem_cons_self, rfl⟩, rfl⟩⟩
  | @deliver k r i' bad peer ik d msg y g e' hi =>
    unfold signs at e
    split at e
    swap
    · cases e
    obtain ⟨w, hw, ⟨⟩⟩ := Option.map_eq_some_iff.1 e.symm
    exact ⟨hi, .inr ⟨w, .inl ⟨_, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e').1), hw⟩, rfl⟩⟩
theorem lent_iff {s : List (Run G κ Γ Y)} : Lent (s.map Run.note) ↔ ∃ r ∈ s, ∃ i f, r.note.forged i = some f ∧ Away s f.1.1 := by
  simp only [Lent, Away, List.mem_map, exists_exists_and_eq_and]
/-- A lent message stays noted. -/
theorem Next.lent {s s' : List (Run G κ Γ Y)} {m} (h : Next c code pk s m s') (t : ∀ r ∈ s, Tidy r.base) (g : ∀ r ∈ s, Heads c pk r) :
    Lent (s.map Run.note) → Lent (s'.map Run.note) := by
  simp only [lent_iff]
  rintro ⟨u, hu, j, f, e, a⟩
  obtain ⟨v, hv, x⟩ : ∃ v ∈ s', (v.note.forged j).isSome ∧ v.note.digest j = some f.1.1 := by
    have own := (g u hu).forged j f e
    cases h with
    | still | other => exact ⟨u, hu, by rw [e]; rfl, own⟩
    | start => exact ⟨u, List.mem_append_left _ hu, by rw [e]; rfl, own⟩
    | opens i e' | abroad _ _ _ _ e' =>
      rcases mem_set_of e' hu with b | ⟨rfl, b⟩
      exacts [⟨u, b, by rw [e]; rfl, own⟩, ⟨_, b, (by rw [e]; rfl : (u.note.forged j).isSome), own⟩]
    | @deliver k r i bad peer ik d msg y x e' hi live =>
      rcases mem_set_of e' hu with b | ⟨rfl, b⟩
      · exact ⟨u, b, by rw [e]; rfl, own⟩
      exact ⟨_, b, forged_next (by rw [e]; rfl), ((Bind.noteAfter_grows c bad peer _ y.1 (t u hu i fun x => live (.inl x)) _ x).digest j _ own).1⟩
  obtain ⟨f', e'⟩ := Option.isSome_iff_exists.1 x.1
  exact ⟨v, hv, j, f', e', Option.some.inj ((((h.heads t g) v hv).forged j f' e').symm.trans x.2) ▸ h.away a⟩
variable (c code) in
/-- What the forger's run keeps until a message is forged in `j`'s name: its signer saw only messages that `j` signed in a run or
abroad, and other strings. -/
def Logged (j : Party) (s : List (Run G κ Γ Y)) (log : List (Bytes × Option Γ.Sig)) : Prop :=
  ∀ m ∈ log.map Prod.fst, m ∉ Set.range (code j) ∨ ∃ w, (Spoke c s j w ∨ Away s w.1) ∧ m = code j w
theorem Logged.next {j : Party} {s s' : List (Run G κ Γ Y)} {log m} (n : Next c code pk s m s') (t : ∀ r ∈ s, Tidy r.base)
    (l : Logged c code j s log) : Logged c code j s' log :=
  fun m hm => (l m hm).imp_right fun ⟨w, a, e⟩ => ⟨w, a.imp (n.spoke t) n.away, e⟩
theorem forgery_some {s : List (Run G κ Γ Y)} {j : Party} : (forgery c j s).isSome ↔ Hit s (third j c) := List.findSome?_isSome_iff
/-- The first message forged in `j`'s name verifies, and the signer did not see it unless it is lent. -/
theorem first_forgery (h : Plain Γ code) {j : Party} (hj : j ≠ c) {s s' : List (Run G κ Γ Y)} {log m f} (n : Next c code pk s m s')
    (l : Logged c code j s log) (no : ¬ Hit s (third j c)) (e : forgery c j s' = some f) :
    m = none ∧ Valid (pk j) (code j f.1) f.2 ∧ (code j f.1 ∉ log.map Prod.fst ∨ Lent (s'.map Run.note)) := by
  obtain ⟨r, hr, e⟩ := List.exists_of_findSome?_eq_some e
  rcases n.forged hr e with ⟨u, hu, e⟩ | ⟨z, -, v, new⟩
  · exact absurd ⟨u, hu, by rw [e]; rfl⟩ no
  rw [(third_facts j c hj).2.2] at v new
  refine ⟨z, v, (Classical.em _).symm.imp_right fun x => ?_⟩
  obtain ⟨w, a, e'⟩ := (l _ x).resolve_left fun a => a ⟨_, rfl⟩
  obtain rfl := h.2 j e'
  exact lent_iff.2 ⟨r, hr, _, f, e, n.away (a.resolve_left new)⟩

variable (c code) [Fintype Yb] [Nonempty Yb] (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ Γ) (j : Party) (k k' : Γ.PK × Γ.SK)
/-- The keys, with `k` for party `j`. -/
def placed : Party → Γ.PK × Γ.SK := if j = c + 1 then two c k k' else two c k' k
/-- The forger's host with the message that it found, its signer and the signer's log. -/
def watch (x : Call G κ ⊕ Ask G κ Γ Yb) (u : (Runs G κ Γ Yb L × Option (Said κ × Γ.Sig)) × List (Bytes × Option Γ.Sig)) :
    OProg G κ (Two Call.Reply Ask.Reply x × (Runs G κ Γ Yb L × Option (Said κ × Γ.Sig)) × List (Bytes × Option Γ.Sig)) :=
  pre c code (fun i => (placed c j k k' i).1) C nm Mac F expandA dg x u.1.1 >>= fun y =>
    (fun z => (y.2.1 z.1, (y.2.2, u.1.2.or (forgery c j y.2.2)), z.2)) <$>
    y.1.elim (pure (none, u.2)) fun m => if m.1 ≠ j then (·, u.2) <$> shut (Γ.sign k'.2 m.2)
      else if u.1.2.isSome then pure (none, u.2) else (fun x => (x, (m.2, x) :: u.2)) <$> shut (Γ.sign k.2 m.2)
omit [Fintype Yb] [Nonempty Yb] in
theorem placed_at {j i : Party} (hj : j ≠ c) (hi : i ≠ c) : placed c j k k' i = if i ≠ j then k' else k := by
  have : (i = c + 1 ∧ j = c + 1 ∨ i ≠ c + 1 ∧ j ≠ c + 1) ↔ i = j := by revert i j c; decide
  unfold placed
  split <;> unfold two <;> split_ifs <;> simp_all
variable {code}
theorem euf_eq [Nonempty Γ.Sig] (h : Plain Γ code) (B : Adversary G κ Γ Yb α) :
    Γ.euf .closed (toEuf c code C nm Mac F expandA dg j B) = (Env.random Call.law).Pr (shut Γ.keygen >>= fun k => shut Γ.keygen >>= fun k' =>
      (fun y => let f := y.2.1.2.elim ([], Classical.arbitrary _) fun f => (code j f.1, f.2)
        Valid k.1 f.1 f.2 ∧ f.1 ∉ y.2.2.map Prod.fst) <$> B.serve (watch c code C nm Mac F expandA dg j k k') (([], none), [])) := by
  rw [← closed_aside, SigScheme.euf]
  congr 1
  rw [via_bind, Signed.shut_via]
  refine .trans ?_ (aside_shut ..).symm
  rw [shut_self]
  congr 1
  funext k
  have tail (r : (Bytes × Γ.Sig) × List (Bytes × Option Γ.Sig)) : (Γ.verify k.1 r.1.1 r.1.2 >>= fun v => pure (v ∧ r.1.1 ∉ r.2.map Prod.fst)) =
      pure (Valid k.1 r.1.1 r.1.2 ∧ r.1.1 ∉ r.2.map Prod.fst) := by rw [plain_eq (h.1 ..)]; rfl
  refine (congrArg _ (funext tail)).trans ?_
  rw [bind_pure_comp, toEuf, aside_serve, ← aside_map]
  congr 1
  simp only [serve_seq, Signed.shut_serve, bind_map_left, map_bind, via_bind, Signed.shut_via, serve_pure, map_pure, bind_pure_comp,
    serve_serve_pair, Functor.map_map, via_map, via_serve, serve_map]
  congr 1
  funext k'
  congr 2
  funext x u
  have pks : (if j = c + 1 then two c k.1 k'.1 else two c k'.1 k.1) = fun i => (placed c j k k' i).1 := by
    funext i
    unfold placed
    split <;> unfold two <;> split <;> rfl
  rw [pks, host_eq c _ C nm Mac F expandA dg h, watch]
  simp only [via_bind, via_via, serve_seq, map_bind, oracle, via_call, serve_via, serve_call, beside, serve_still, bind_map_left, via_map,
    serve_map, Functor.map_map]
  congr 1
  funext y
  congr 1
  rcases y with ⟨_ | ⟨i, m⟩, y⟩
  · rfl
  simp only [Option.elim, outerCall, serve_call, via_call]
  split
  · rw [Signed.shut_serve, via_map, Signed.shut_via]
  split
  · rfl
  · simp only [serve_call, beside, SigScheme.oracle, via_map, Signed.shut_via]
    exact congrArg _ (via_eq_shut ..)
theorem hit_le [Nonempty Γ.Sig] (h : Plain Γ code) {j : Party} (hj : j ≠ c) (B : Adversary G κ Γ Yb α) :
    (Env.random Call.law).Pr ((fun y => Hit y.2 (third j c) ∧ ¬ Lent (y.2.map Run.note)) <$> play c code C nm Mac F expandA dg B) ≤
      Γ.euf .closed (toEuf c code C nm Mac F expandA dg j B) := by
  have e : ((fun y => Hit y.2 (third j c) ∧ ¬ Lent (y.2.map Run.note)) <$> play c code C nm Mac F expandA dg B).Same
      (shut Γ.keygen >>= fun k => shut Γ.keygen >>= fun k' => (fun y => Hit y.2 (third j c) ∧ ¬ Lent (y.2.map Run.note)) <$>
        B.serve (keyed c code C nm Mac F expandA dg (placed c j k k')) []) := by
    rw [play_eq c C nm Mac F expandA dg h]
    simp only [keys, bind_assoc, pure_bind, map_bind, placed]
    split
    · rfl
    · exact shut_comm _ _ _
  rw [e.pr, euf_eq c C nm Mac F expandA dg j h]
  refine Prog.Below.pr (Prog.Below.right _ fun k => Prog.Below.right _ fun k' => ?_) _
  let pk (i : Party) := (placed c j k k' i).1
  have mine : pk j = k.1 := by simp only [pk, placed_at c k k' hj hj, ne_eq, not_true, if_false]
  refine until_won (h := keyed c code C nm Mac F expandA dg (placed c j k k')) (h' := watch c code C nm Mac F expandA dg j k k')
    (Near := fun s u => u.1 = (s, none) ∧ ((∀ r ∈ s, Tidy r.base) ∧ ∀ r ∈ s, Heads c pk r) ∧ Logged c code j s u.2 ∧ ¬ Hit s (third j c))
    (Won := fun u => ∃ f, u.1.2 = some f ∧ Valid k.1 (code j f.1) f.2 ∧ code j f.1 ∉ u.2.map Prod.fst)
    (Lost := fun s => ((∀ r ∈ s, Tidy r.base) ∧ ∀ r ∈ s, Heads c pk r) ∧ Lent (s.map Run.note))
    (E := fun _ s => Hit s (third j c) ∧ ¬ Lent (s.map Run.note))
    (E' := fun _ u => let f := u.1.2.elim ([], Classical.arbitrary _) fun f => (code j f.1, f.2)
      Valid k.1 f.1 f.2 ∧ f.1 ∉ u.2.map Prod.fst) ?_ ?_ ?_ (fun _ _ _ n e => n.2.2.2 e.1)
    (fun x s l => leaves_mono (hostBy_next c code pk C nm Mac F expandA dg _ x s) fun _ ⟨_, n⟩ =>
      ⟨⟨n.tidy l.1.1, n.heads l.1.1 l.1.2⟩, n.lent l.1.1 l.1.2 l.2⟩) (fun _ _ l e => e.2 l.2) B ⟨rfl, ⟨nofun, nofun⟩, nofun, nofun⟩
  · rintro x s ⟨_, log⟩ ⟨rfl, t, l, no⟩
    refine Lock.same (pre_next c code pk C nm Mac F expandA dg x s) ?_
    rintro ⟨m, f, s'⟩ n
    have t' := And.intro (n.tidy t.1) (n.heads t.1 t.2)
    have fin {log'} (z) (l' : Logged c code j s' log') (same : m = none → log' = log) :
        (f z = f z ∧ (s', none.or (forgery c j s')) = (s', none) ∧ ((∀ r ∈ s', Tidy r.base) ∧ ∀ r ∈ s', Heads c pk r) ∧
          Logged c code j s' log' ∧ ¬ Hit s' (third j c)) ∨
        (∃ v, none.or (forgery c j s') = some v ∧ Valid k.1 (code j v.1) v.2 ∧ code j v.1 ∉ log'.map Prod.fst) ∨
          ((∀ r ∈ s', Tidy r.base) ∧ ∀ r ∈ s', Heads c pk r) ∧ Lent (s'.map Run.note) := by
      rcases e : forgery c j s' with _ | v
      · exact .inl ⟨rfl, rfl, t', l', fun a => by simpa [e] using forgery_some.2 a⟩
      · obtain ⟨z, a, b⟩ := first_forgery h hj n l no e
        exact .inr (b.imp (fun b => ⟨v, rfl, mine ▸ a, same z ▸ b⟩) fun b => ⟨t', b⟩)
    rcases m with _ | ⟨i, b⟩
    · exact Lock.pure (fin _ (l.next n t.1) fun _ => rfl)
    simp only [Option.elim, placed_at c k k' hj n.signed.1]
    split
    · rw [Functor.map_map]
      exact Lock.all _ fun z => fin z (l.next n t.1) nofun
    next a =>
    obtain rfl := not_not.1 a
    rw [if_neg nofun, Functor.map_map]
    exact Lock.all _ fun z => fin z (List.forall_mem_cons.2 ⟨n.signed.2, l.next n t.1⟩) nofun
  · rintro x ⟨⟨s, _⟩, log⟩ ⟨v, rfl, w⟩
    refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) ?_
    rintro ⟨m, f, s'⟩ -
    refine leaves_map _ (leaves_mono (P := fun z => z.2 = log) ?_ fun z hz => ⟨v, rfl, hz ▸ w⟩)
    rcases m with _ | ⟨i, b⟩
    · rfl
    simp only [Option.elim]
    split
    · exact leaves_map _ (leaves_all (fun _ => rfl) _)
    · rfl
  · rintro - ⟨⟨s, _⟩, log⟩ ⟨v, rfl, w⟩
    exact w
theorem forges : Forges := by
  intro G κ Γ _ Yb _ _ L C nm Mac F expandA c code dg α B h
  have n₁ : c + 1 ≠ c := (by decide : ∀ c : Party, c + 1 ≠ c) c
  have n₂ : c + 2 ≠ c := (by decide : ∀ c : Party, c + 2 ≠ c) c
  rw [chance, forgeries]
  refine (Env.pr_le_add_of_imp (Env.random Call.law) (play c code C nm Mac F expandA dg B)
    (A := fun y => Forged (y.2.map Run.note) ∧ ¬ Lent (y.2.map Run.note))
    (B := fun y => Hit y.2 (third (c + 1) c) ∧ ¬ Lent (y.2.map Run.note))
    (C := fun y => Hit y.2 (third (c + 2) c) ∧ ¬ Lent (y.2.map Run.note)) fun y hy a => ?_).trans
    (add_le_add (hit_le c C nm Mac F expandA dg h n₁ B) (hit_le c C nm Mac F expandA dg h n₂ B))
  have away : Leaves (fun y => ¬ Hit y.2 c) (play c code C nm Mac F expandA dg B) := by
    rw [play_eq c C nm Mac F expandA dg h]
    refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun ks _ => leaves_serve (Inv := fun s => ¬ Hit s c)
      (fun x s hs => leaves_mono (hostBy_next c code _ C nm Mac F expandA dg _ x s) ?_) B nofun
    rintro _ ⟨_, n⟩ ⟨r, hr, a⟩
    obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 a
    exact (n.forged hr e).elim (fun ⟨u, hu, e⟩ => hs ⟨u, hu, by rw [e]; rfl⟩) fun a => a.2.1 rfl
  obtain ⟨i, hi⟩ := forged_iff.1 a.1
  have ne : i ≠ c := fun x => Bind.law_leaves _ away y hy (x ▸ hi)
  rcases (by decide : ∀ i c : Party, i ≠ c → i = third (c + 1) c ∨ i = third (c + 2) c) i c ne with x | x
  exacts [.inl ⟨x ▸ hi, a.2⟩, .inr ⟨x ▸ hi, a.2⟩]
end Nunatak.Engine.Keygen.Signed
