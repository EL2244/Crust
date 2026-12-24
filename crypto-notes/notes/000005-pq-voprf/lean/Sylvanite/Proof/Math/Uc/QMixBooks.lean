import Sylvanite.Proof.Math.Uc.QMixLeftDefs
/-! The wrapper's books are those of the middle game, until two keys share a reference. -/
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace Sylvanite.Final.Uc.Left
open Quantum Model Inside Swap Mix
open Sylvanite.Comp hiding pure
variable {Q O Leak α β γ τ υ : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {M : Reg Q} {W : World Q R O} {D : Dummy S} {fgn : List Bytes → Q → Bool}
  {Y : Engine M W Leak} {v : Bool} {out : Y.σ → Site → W.M.Prog (Option O)}
  {h : ∀ x : XQ (R := R) M (No Q), τ → PMF (Swap.XR (Leak := Leak) M (No Q) x × τ)} {F : ∀ q, R q}
  {g : ∀ x, υ → PMF (SumR W.M.RE (SumR R fun _ => O) x × υ)}
  {Φ : Option (List Bytes) → List S.CK → τ → Mix.Low Y → υ → Prop} {Ok : Log Q R → Prop}
  {Valid : Bytes → S.CK → Prop}

theorem step_bind (made lim q) (s : Mid D × Mix.Low Y) (e : s.1.flags.bind) :
    (Mix.step D Y v out made lim q s).Ends fun o => o.2.1.flags.bind := by
  have m : ∀ {A B} (c : W.M.Prog A) (f : A → B × Mid D × Mix.Low Y), (∀ a, (f a).2.1.flags.bind) →
      (f <$> c).Ends fun o => o.2.1.flags.bind := fun c f hf => .bind' _ fun a => .pure _ (hf a)
  have lv : ∀ q i d, (Mix.onLive D Y v q i d s).Ends fun o => o.2.1.flags.bind := fun q i d => by
    unfold Mix.onLive; split
    exacts [m _ _ fun _ => e, .pure _ e]
  obtain ⟨s, t⟩ := s
  rcases q with ((J | q) | q) | q
  iterate 3 exact m _ _ fun _ => e
  rcases q with ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | ((⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩)
  · exact h.elim
  · exact .pure _ e
  · exact lv (.corrupt _) _ _
  · exact lv (.upkeep _) _ _
  · exact lv (.eval ..) _ _
  · exact lv (.value ..) _ _
  · exact lv (.check ..) _ _
  all_goals simp only [Mix.step, Mix.answer]
  · refine .bind' _ fun ⟨⟨_, ck⟩, _⟩ => ?_
    cases ck with
    | none => exact .pure _ e
    | some ck =>
      dsimp only; split_ifs
      exacts [m _ _ fun _ => e, .pure _ e, m _ _ fun _ => .inl e]
  · split_ifs
    exacts [m _ _ fun _ => e, m _ _ fun ⟨⟨_, o⟩, _⟩ => by cases o; exacts [e, .inl e], .pure _ e]
  · split
    exacts [.pure _ e, m _ _ fun _ => e, m _ _ fun _ => e]
  · split
    · exact .pure _ e
    split_ifs
    · exact .pure _ e
    refine Ends.bind (P := fun o => o.2.1.flags.bind) ?_ fun o ho => .pure _ ho
    split
    · exact m _ _ fun _ => e
    · refine .bind' _ fun ⟨⟨⟨_, ls⟩, _⟩, _⟩ => ?_
      cases ls
      exacts [.pure _ e, .bind' _ fun _ => .pure _ e]

theorem run_hashed (I : Inside S) (fr) (c : Comp Q R β) (n : TS (τ := τ) I) :
    (Swap.hashed (S := S) (M := M) (free := No Q) c).run (atF h fr I F) n =
      (c.run (lookF h fr F n.2.1) n.2.2).map fun o => (o.1, n.1, n.2.1, o.2) := by
  obtain ⟨l, P, t⟩ := n
  rw [Swap.hashed, run_subst]
  refine (run_map_state' (fun t => (l, P, t)) (fun q t => ?_) c t).symm
  simp [op, atF, innerT, lookF]

theorem run_ext (I : Inside S) (fr) (x) (n : TS (τ := τ) I) :
    (op (S := S) (.out x)).run (atF h fr I F) n = (h x n.2.2).map fun o => (o.1, n.1, n.2.1, o.2) := by
  simp [op, atF, innerT]

theorem run_query₀ (I : Inside S) (fr) (q) (n : TS (τ := τ) I) :
    (op (S := S) (.query q)).run (atF h fr I F) n =
      (h (.inl (.inl (.query (overQuery (n.2.1 ++ tbl F (M.D.toList.filter fr)) q)))) n.2.2).map
        fun o => (o.1, n.1, n.2.1, o.2) := by
  obtain ⟨H', e, hH⟩ := run_readAll (R := R) (hash := ask) (h := fun q u => PMF.pure (F q, u))
    (s := ()) (H := F) (by simp) (M.D.toList.filter fr)
  have e' := congrArg (PMF.map Prod.fst) ((eval_eq_run (H := F) _ ()).symm.trans e)
  rw [PMF.map_comp, PMF.pure_map] at e'
  have e'' := (PMF.map_id _).symm.trans e'
  have : tbl H' (M.D.toList.filter fr) = tbl F (M.D.toList.filter fr) :=
    List.map_congr_left fun x hx => by rw [hH x hx]
  simp only [op, atF, innerT, run_ask, eval_bind, e'', PMF.pure_bind, eval_map, eval_coin]
  rw [← this]

variable (D) in
/-- A session on both sides. -/
def Sess (held : List (Option (ℕ ⊕ S.CK))) (a : Option (ℕ ⊕ Unit)) (x : Option (D.inside fgn).St) :
    Option (ℕ ⊕ Session × D.St) → Prop
  | none => a = none ∨ (a = some (.inr ()) ∧ x = none)
  | some (.inl k) => a = some (.inl k)
  | some (.inr (e, st)) => a = some (.inr ()) ∧
      ∃ ck, x = some ((ck, e.tag, e.inputs), st) ∧ e.ref = S.cref ck ∧ some (.inr ck) ∈ held

theorem Sess.mono {held held' a x b} (e : Sess D (fgn := fgn) held a x b) (hh : held ⊆ held') :
    Sess D held' a x b := by
  rcases b with _ | k | ⟨b, st⟩
  exacts [e, e, ⟨e.1, e.2.imp fun _ p => ⟨p.1, p.2.1, hh p.2.2⟩⟩]

variable (Ok) in
structure Books (l : List Bytes) (ks : List S.CK) (a : Skel S) (L : List (ℕ × (D.inside fgn).St))
    (P : Log Q R) (m : Mid D) : Prop where
  live : a.live = m.live
  labels : a.labels = m.labels
  held : a.held = m.held
  loads : a.loads = m.loads
  starts : a.starts = m.starts
  valid : a.valid = m.valid
  rejected : a.rejected = m.rejected
  asked : a.asked = m.asked
  patch : P = m.patch
  ok : Ok P
  early : a.early = true ↔ m.flags.early
  len : a.sessions.length = m.sessions.length
  sess : ∀ j, Sess D m.held a.sessions[j]?.join (Swap.get L j) m.sessions[j]?.join
  keys : ∀ ck, some (.inr ck) ∈ m.held ↔ ck ∈ ks
  other : ∀ ck ∈ ks, S.cref ck ∉ l
  uniq : ∀ ck ∈ ks, ∀ ck' ∈ ks, S.cref ck' = S.cref ck → ck' = ck
  seen : ∀ r ∈ m.valid, ∃ ck ∈ ks, S.cref ck = r

theorem sess_append {held} {A : List (Option (ℕ ⊕ Unit))} {B : List (Option (ℕ ⊕ Session × D.St))}
    {G G' : ℕ → Option (D.inside fgn).St} (len : A.length = B.length)
    (e : ∀ j, Sess D held A[j]?.join (G j) B[j]?.join) {a b} (hG : ∀ j, j ≠ A.length → G' j = G j)
    (n : Sess D held a (G' A.length) b) (j) : Sess D held (A ++ [a])[j]?.join (G' j) (B ++ [b])[j]?.join := by
  rcases lt_trichotomy j A.length with p | rfl | p
  · rw [List.getElem?_append_left p, List.getElem?_append_left (len ▸ p), hG j p.ne]; exact e j
  · rw [List.getElem?_concat_length, len, List.getElem?_concat_length, ← len]; exact n
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; exact .inl rfl

variable (B : Backend D fgn Y v out h F g Φ Ok Valid) {l : List Bytes} {ks : List S.CK}
include B

theorem oracle (P) (c : Comp Q R β) {t t' u} (e : Φ (some l) ks t t' u) :
    Lift (Both Y (Φ (some l) ks)) 0 (c.run (lookF h (fgn l) F P) t) ((onOracle Y P c t').run g u) := by
  rw [onOracle, run_sim]
  refine .map_right ((run_lift_zero (fun t (b : Mix.Low Y × υ) => Φ (some l) ks t b.1 b.2) ?_ c
    (s := t) (t := (t', u)) e).mono (fun _ _ p => p) le_rfl)
  rintro q t ⟨t', u⟩ e
  simp only [compose, lookF, lookT]
  cases P.get q with
  | some r => simp only [Option.elim, pure_def, run_pure, PMF.pure_map]; exact .pure ⟨rfl, e⟩
  | none =>
    have := B.hash l ks q t t' u e
    refine .map_right ?_
    by_cases hf : fgn l q <;> simp only [hf, if_true, Bool.false_eq_true, if_false] at this ⊢
    · simpa [PMF.pure_map] using this
    · simpa using this

theorem outs {P ck tag t'} (hP : Ok P) (hk : ck ∈ ks) (ho : S.cref ck ∉ l)
    (hu : ∀ ck' ∈ ks, S.cref ck' = S.cref ck → ck' = ck) (L : List (Bytes × Option Bytes)) :
    Joint (lookF h (fgn l) F P) g (fun t u => Φ (some l) ks t t' u)
      (L.mapM fun p => (·.getD []) <$> D.fn ck p.2 tag p.1)
      (L.mapM fun p => out t'.1 (S.cref ck, p.2, tag, p.1))
      fun a b t u => a = b.map (·.elim [] W.bytes) ∧ Φ (some l) ks t t' u := by
  induction L with
  | nil => exact .pure fun _ _ p => ⟨rfl, p⟩
  | cons p L ih =>
    simp only [List.mapM_cons]
    refine .bind (Ψ := fun a b t u => a = b.elim [] W.bytes ∧ Φ (some l) ks t t' u) (fun t u e => ?_)
      fun a b => .of_pre ?_
    · rw [run_map]; exact .map_left (B.out l ks P ck p.2 tag p.1 t t' u e hP hk ho hu)
    · rintro rfl
      exact ih.bind fun _ _ => .pure fun _ _ p => ⟨by rw [p.1]; rfl, p.2⟩

omit B in
variable (Φ Ok) in
def Rel₀ (l : List Bytes) (a : Skel S × TS (τ := τ) (D.inside fgn)) (b : (Mid D × Mix.Low Y) × υ) : Prop :=
  ∃ ks, Books Ok l ks a.1 a.2.1 a.2.2.1 b.1.1 ∧ Φ (some l) ks a.2.2.2 b.1.2 b.2

omit B in
variable (Φ Ok) in
abbrev After (l : List Bytes) (o : (γ × Skel S) × TS (τ := τ) (D.inside fgn))
    (o' : (γ × Mid D × Mix.Low Y) × υ) : Prop :=
  o'.1.2.1.flags.bind ∨ (o.1.1 = o'.1.1 ∧ Rel₀ Φ Ok l (o.1.2, o.2) (o'.1.2, o'.2))

theorem viaCall (q : Call (No Q)) {L P t t' u} (e : Φ (some l) ks t t' u) {f : _ → γ × Skel S}
    {f' : _ → γ × Mid D × Mix.Low Y}
    (hf : ∀ r t', (f r).1 = (f' (r, t')).1 ∧ (f' (r, t')).2.2 = t' ∧ Books Ok l ks (f r).2 L P (f' (r, t')).2.1) :
    Lift (After Φ Ok l) 0 ((f <$> ext (M := M) q).run (atF h (fgn l) (D.inside fgn) F) (L, P, t))
      ((f' <$> fn (S := S) Y v q t').run g u) := by
  rw [run_map, run_map, ext, run_ext, PMF.map_comp]
  refine .map_iff ((B.call _ ks q t t' u e).mono ?_ le_rfl)
  rintro ⟨r, t⟩ ⟨⟨_, t'⟩, u⟩ ⟨rfl : r = _, p⟩
  obtain ⟨a, b, c⟩ := hf r t'
  exact .inr ⟨a, ks, c, by dsimp only; rw [b]; exact p⟩

theorem step_rel (made lim q) {a L P t m t' u} (b : Books Ok (refs made) ks a L P m)
    (e : Φ (some (refs made)) ks t t' u) :
    Lift (After Φ Ok (refs made)) 0
      ((Swap.step made lim q a).run (atF h (fgn (refs made)) (D.inside fgn) F) (L, P, t))
      ((Mix.step D Y v out made lim q (m, t')).run g u) := by
  obtain rfl := b.patch
  have done : ∀ {γ} {x y : γ} {a' m'}, x = y → Books Ok (refs made) ks a' L m.patch m' → Lift (After Φ Ok (refs made)) 0
      ((pure (x, a') : SProg S M (No Q) _).run (atF h (fgn (refs made)) (D.inside fgn) F) (L, m.patch, t))
      ((pure (y, m', t') : W.M.Prog _).run g u) := fun p b => .pure (.inr ⟨p, ks, b, e⟩)
  have lv : ∀ q i d, Lift (After Φ Ok (refs made)) 0
      ((Swap.onLive a i q d).run (atF h (fgn (refs made)) (D.inside fgn) F) (L, m.patch, t))
      ((Mix.onLive D Y v q i d (m, t')).run g u) := fun q i d => by
    unfold Swap.onLive Mix.onLive
    rw [b.live]; dsimp only; split
    exacts [viaCall B q e fun _ _ => ⟨rfl, rfl, b⟩, done rfl b]
  have hd : ∀ {x} {a' : Skel S} {m' : Mid D}, (∀ ck, x ≠ some (.inr ck)) → m'.held = m.held ++ [x] →
      ∀ ck, some (.inr ck) ∈ m'.held ↔ ck ∈ ks := fun hx e ck => by
    rw [e, List.mem_append, b.keys, List.mem_singleton]; exact or_iff_left fun e => hx ck e.symm
  have ps : ∀ l₀ l' ref {t t' u}, Φ (some (refs made)) ks t t' u → Lift (After Φ Ok (refs made)) 0
      ((Swap.pass l' a).run (atF h (fgn (refs made)) (D.inside fgn) F) (L, m.patch, t))
      ((passOn D Y v l₀ l' ref (m, t')).run g u) := fun l₀ l' ref _ _ _ e =>
    viaCall B _ e fun r _ => ⟨rfl, rfl, { b with
      held := by rw [b.held, b.loads], loads := by rw [b.loads]
      sess := fun j => (b.sess j).mono (List.subset_append_left ..)
      keys := hd (a' := a) (by cases r.2 <;> simp) rfl }⟩
  have no : ∀ early (fl : Flags), (early = true ↔ fl.early) → Books Ok (refs made) ks
      { a with held := a.held ++ [none], early := early } L m.patch { m with held := m.held ++ [none], flags := fl } :=
    fun _ _ p => { b with
      held := by rw [b.held], early := p, sess := fun j => (b.sess j).mono (List.subset_append_left ..)
      keys := hd (a' := a) (by simp) rfl }
  have plain : ∀ {γ} {p : PMF (γ × τ)} {c : W.M.Prog (γ × Mix.Low Y)},
      Lift (Both Y (Φ (some (refs made)) ks)) 0 p (c.run g u) → Lift (After Φ Ok (refs made)) 0
      (p.map fun o => ((o.1, a), L, m.patch, o.2)) ((Prod.map id (m, ·) <$> c).run g u) := fun p => by
    rw [run_map]
    exact .map_iff (p.mono (fun _ _ p => .inr ⟨p.1, ks, b, p.2⟩) le_rfl)
  rcases q with ((J | q) | q) | q
  · simp only [Swap.step]
    erw [run_map, run_ext, PMF.map_comp]
    exact plain (B.act _ ks J t t' u e)
  · simp only [Swap.step, Mix.step]
    erw [run_map, run_query₀, PMF.map_comp]
    exact plain (B.query _ ks m.patch q t t' u e)
  · have := run_hashed (h := h) (F := F) (D.inside fgn) (fgn (refs made)) (ask q) (L, m.patch, t)
    rw [Swap.hashed, subst_ask] at this
    simp only [Swap.step, Mix.step]
    erw [run_map, this, PMF.map_comp]
    exact plain (oracle B m.patch _ e)
  rcases q with ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | ((⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, tag, xs⟩ | ⟨j, r⟩)
  · exact h.elim
  · exact done (by rw [b.live, b.labels]) { b with
      live := by rw [b.live, b.labels], labels := by rw [b.labels] }
  · exact lv (.corrupt _) _ _
  · exact lv (.upkeep _) _ _
  · exact lv (.eval ..) _ _
  · exact lv (.value ..) _ _
  · exact lv (.check ..) _ _
  all_goals simp only [Swap.step, Mix.step, Swap.answer, Mix.answer]
  · rw [run_bind, run_bind, run_hashed, PMF.bind_map]
    refine (add_zero (0 : ENNReal)) ▸ (oracle B m.patch _ e).bind ?_
    rintro ⟨⟨x, ck⟩, t⟩ ht ⟨⟨_, t'⟩, u⟩ - ⟨rfl : (x, ck) = _, e⟩
    cases ck with
    | none => exact .pure (.inr ⟨rfl, ks, no _ _ b.early, e⟩)
    | some ck =>
      simp only [Function.comp, Swap.sort, b.live]
      split_ifs with h₁ h₂
      · exact ps _ _ _ e
      · exact .pure (.inr ⟨rfl, ks, { no true { m.flags with early := True } (by simp) with live := rfl }, e⟩)
      · rw [run_map]
        refine .map_right (.of_forall fun o ho o' ho' => ?_)
        cases (PMF.mem_support_pure_iff _ _).1 ho
        by_cases hb : ∃ ck', some (.inr ck') ∈ m.held ∧ S.cref ck' = S.cref ck ∧ ck' ≠ ck
        · exact .inl (.inr hb)
        push Not at hb
        refine .inr ⟨rfl, ck :: ks, { b with
          live := rfl, held := by rw [b.held]; rfl, valid := by rw [b.valid]
          sess := fun j => (b.sess j).mono (List.subset_append_left ..)
          keys := fun c => by simp [keep, b.keys, or_comm]
          other := by simpa using ⟨h₁, b.other⟩
          uniq := ?_, seen := ?_ },
          B.accept _ ks pk ck t t' u e (B.valid _ m.patch pk ref _ b.ok _ ht ck rfl) o' ho'⟩
        · simp only [List.forall_mem_cons]
          exact ⟨⟨fun _ => trivial, fun c hc => hb c ((b.keys c).2 hc)⟩, fun c hc =>
            ⟨fun p => (hb c ((b.keys c).2 hc) p.symm).symm, b.uniq c hc⟩⟩
        · simp only [List.forall_mem_cons]
          exact ⟨⟨ck, by simp, rfl⟩, fun r hr => (b.seen r hr).imp fun _ p => ⟨by simp [p.1], p.2⟩⟩
  · rw [b.valid]
    split_ifs with h₁ h₂
    · exact ps _ _ _ e
    · rw [run_map, run_map, run_hashed, PMF.map_comp]
      refine .map_iff ((oracle B m.patch _ e).mono_support ?_)
      rintro ⟨⟨x, ck⟩, t⟩ ht ⟨⟨_, t'⟩, u⟩ - ⟨rfl : (x, ck) = _, e⟩
      cases ck with
      | none => exact .inr ⟨rfl, ks, { no _ _ b.early with valid := rfl }, e⟩
      | some ck =>
        by_cases hb : ∃ ck', some (.inr ck') ∈ m.held ∧ S.cref ck' = S.cref ck ∧ ck' ≠ ck
        · exact .inl (.inr hb)
        push Not at hb
        obtain ⟨c, hc, hr⟩ := b.seen ref h₂
        obtain rfl := hb c ((b.keys c).2 hc) (hr.trans (ends_run (B.pinned sh ref) _ _ _ ht ck rfl).symm)
        exact .inr ⟨rfl, ks, { b with
          held := by simp [keep, b.held], valid := rfl
          sess := fun j => (b.sess j).mono (List.subset_append_left ..)
          keys := fun c' => by simpa [keep, b.keys] using fun p => p ▸ hc }, e⟩
    · exact done rfl { no _ _ b.early with valid := rfl }
  · rw [b.held]
    rcases ek : m.held[k]?.join with _ | k' | ck
    · exact done rfl { b with
        held := rfl, len := by simp [b.len]
        sess := sess_append b.len b.sess (fun _ _ => rfl) (.inl rfl) }
    · exact viaCall B _ e fun r _ => ⟨rfl, rfl, { b with
        held := rfl, len := by simp [b.len], starts := by rw [b.starts]
        sess := sess_append b.len b.sess (fun _ _ => rfl) (by
          rw [b.starts]; cases r.2; exacts [.inl rfl, rfl]) }⟩
    · have hck : some (.inr ck) ∈ m.held := List.mem_of_getElem? (Option.join_eq_some_iff.1 ek)
      simp only [op, run_map, run_ask, atF_start, Dummy.inside, PMF.map_comp]
      refine .map_iff ((oracle B m.patch _ e).mono_support ?_)
      rintro ⟨⟨⟨x, o⟩, E⟩, t⟩ ht ⟨⟨_, t'⟩, u⟩ - ⟨rfl : ((x, o), E) = _, e⟩
      refine .inr ⟨by cases o <;> rfl, ks, { b with
        held := rfl, len := by simp [b.len], asked := by simp [b.asked], patch := rfl
        ok := B.append _ _ (ends_run (B.start ..) _ _ _ ht) b.ok
        sess := sess_append b.len b.sess (fun j hj => by simp [lookup_put, Function.update_of_ne hj]) ?_ }, e⟩
      cases o with
      | none => exact .inr ⟨rfl, by simp [lookup_put]⟩
      | some o => exact ⟨rfl, ck, by simp [lookup_put], rfl, hck⟩
  · have hs := b.sess j
    rw [b.rejected]
    rcases ej : m.sessions[j]?.join with _ | j' | ⟨s, st⟩ <;> rw [ej] at hs
    · rcases hs with hs | ⟨hs, hx⟩ <;> rw [hs]
      · exact done rfl b
      · dsimp only; split_ifs
        · exact done rfl b
        · simp only [op, run_map, run_ask, atF_finish, hx, Option.elim, PMF.pure_map]
          exact done rfl b
    · rw [show _ = _ from hs]; dsimp only; split_ifs
      · exact done rfl b
      · rw [Functor.map_map]
        exact viaCall B _ e fun r _ => ⟨rfl, rfl, { b with rejected := rfl }⟩
    · obtain ⟨hs, ck, hx, hr, hck⟩ := hs
      rw [hs]; dsimp only; split_ifs
      · exact done rfl b
      have hk := (b.keys ck).1 hck
      have nb : ∀ st' n, Books Ok (refs made) ks { a with rejected := n } (put L j (some ((ck, s.tag, s.inputs), st')))
          m.patch { m with sessions := m.sessions.set j (some (.inr (s, st'))), rejected := n } := fun st' n =>
        { b with
          rejected := rfl, len := by simp [b.len]
          sess := fun i => by
            by_cases hi : i = j
            · subst hi
              have : i < m.sessions.length := by
                by_contra hn; simp [List.getElem?_eq_none (not_lt.1 hn)] at ej
              rw [List.getElem?_set_self this]
              exact ⟨hs, ck, by simp [lookup_put], hr, hck⟩
            · rw [List.getElem?_set_ne (Ne.symm hi), lookup_put, Function.update_of_ne hi]
              exact b.sess i }
      simp only [op, run_map, run_ask, atF_finish, hx, Option.elim, Dummy.inside, run_bind, PMF.map_comp,
        PMF.map_bind]
      refine (add_zero (0 : ENNReal)) ▸ (oracle B m.patch _ e).bind ?_
      rintro ⟨⟨⟨x, ls⟩, st'⟩, t⟩ - ⟨⟨_, t'⟩, u⟩ - ⟨rfl : ((x, ls), st') = _, e⟩
      cases ls with
      | none =>
        simp only [pure_def, run_pure, PMF.pure_map]
        exact .pure (.inr ⟨rfl, ks, nb _ _, e⟩)
      | some ls =>
        simp only [hr, ← map_eq_pure_bind, run_map, PMF.map_comp]
        refine .map_iff ((outs B b.ok hk (b.other ck hk) (b.uniq ck hk) _ t u e).mono ?_ le_rfl)
        rintro ⟨ys, t⟩ ⟨ys', u⟩ ⟨rfl : ys = _, e⟩
        exact .inr ⟨rfl, ks, { nb _ _ with }, e⟩

theorem keys_rel (u) {t t' w} (e : Φ none [] t t' w) :
    Lift (Both Y (Φ none [])) 0 (Comp.run h (Inside.keys (R := R) (M := M) (free := No Q) (Leak := Leak) u) t)
      ((firstKeys (S := S) Y v u t').run g w) := by
  induction u with
  | zero => exact .pure ⟨rfl, e⟩
  | succ u ih =>
    simp only [Inside.keys, firstKeys]
    erw [run_bind, run_bind]
    refine (add_zero (0 : ENNReal)) ▸ ih.bind ?_
    rintro ⟨ks, t⟩ - ⟨⟨_, t'⟩, w⟩ - ⟨rfl : ks = _, e⟩
    erw [run_map, run_map, run_ask]
    exact .map_iff ((B.call _ _ (.key none) t t' w e).mono (fun _ _ p => ⟨congrArg (ks ++ [·]) p.1, p.2⟩) le_rfl)

theorem books (u lim) (Z : Env (qrom R M) (No Q) Leak α)
    (j : List (Ask S) → Comp Q R β) {t₀ u₀} (h₀ : Φ none [] t₀ (Y.init, {}) u₀) :
    Lift (Agree D) 0 (wrapAt (D.inside fgn) h F u lim Z j t₀)
      (((midJ D Y v out u lim Z j).run g u₀).map Prod.fst) := by
  rw [wrapAt, midJ, run_bind, PMF.map_bind]
  refine (add_zero (0 : ENNReal)) ▸ (keys_rel B u h₀).bind ?_
  rintro ⟨made, t⟩ - ⟨⟨_, t'⟩, w⟩ - ⟨rfl : made = _, e⟩
  dsimp only
  rw [run_bind, PMF.map_bind]
  refine .bind_right fun o ho => ?_
  have e := B.names _ t t' w e o ho
  rw [judge, skel, run_bind, run_bind, PMF.map_bind, PMF.map_bind]
  erw [run_sim, run_sim]
  rw [PMF.bind_map, PMF.bind_map]
  refine (add_zero (0 : ENNReal)) ▸ (run_until_bad (Rel₀ Φ Ok (refs made)) (fun _ => False)
    (fun b => b.1.1.flags.bind) (by simp) (fun q b hb r hr => ?_) (fun q a b p _ _ => ?_) Z
    (s := ({}, [], [], t)) (t := (({}, o.1), o.2)) ⟨[], ?_, e⟩).bind ?_
  · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ends_run (step_bind made lim q b.1 hb) _ _ r' hr'
  · obtain ⟨ks, p₁, p₂⟩ := p
    exact .map_iff ((step_rel B made lim q p₁ p₂).mono (fun _ _ p => .inr p) le_rfl)
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, B.nil, by simp, rfl, fun _ => .inl rfl, by simp,
      by simp, by simp, by simp⟩
  rintro ⟨x, a, L, P, t⟩ - ⟨y, ⟨m, t'⟩, w⟩ - (f | f | ⟨rfl : x = y, ks, b, e⟩)
  · exact f.elim
  · simp only [Function.comp, run_map, PMF.map_comp]
    exact .map_right (.of_forall fun _ _ _ _ => .inl f)
  · simp only [Function.comp, run_map, run_hashed, PMF.map_comp]
    rw [show a.asked = m.asked from b.asked, ← show P = m.patch from b.patch]
    exact .map_iff ((oracle B P _ e).mono (fun _ _ p => .inr ⟨rfl, p.1, b.early⟩) le_rfl)

end Sylvanite.Final.Uc.Left
