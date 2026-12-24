import Sylvanite.Spec.Lemmas.Math.Final.ClientVerif
import Sylvanite.Proof.Math.Final.ClientCanon
import Sylvanite.Proof.Math.Final.ClientSym
/-! Verifiability as an event that an environment can watch for, and uniqueness from it. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Cl Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α σ : Type}
  {ok : (∀ q, R q) → Prop} (S : Scheme Q R Leak)

structure Watch where
  valid : List (Bytes × Bytes) := []
  refs : Refs := []
  infos : List (Option (Bytes × Bytes × List Bytes)) := []
  bad : Bool := false

/-- `agrees`, where an undefined value counts as the empty string, for at most `nOut` inputs. -/
def outTest (valid : List (Bytes × Bytes)) (a : Bytes × Bytes × List Bytes) (y : List Bytes) :
    Comp Q R Bool :=
  match valid.lookup a.1 with
  | some pk => if y.length ≠ a.2.2.length ∨ S.nOut < a.2.2.length then pure false else
    every ((a.2.2.zip y).map fun io => (decide <| ·.getD [] = io.2) <$> S.fn pk a.1 a.2.1 io.1)
  | none => pure false

def notice : ∀ q : Cli (List Bytes), q.Ans Leak → Watch → Comp Q R Watch
  | .load (.full pk _), r, w =>
    pure { w with valid := w.valid ++ r.2.toList.map (·, pk), refs := w.refs ++ [r.2] }
  | .load (.short ..), r, w => pure { w with refs := w.refs ++ [r.2] }
  | .start k t xs, r, w => pure { w with
      infos := w.infos ++ [r.2.bind fun _ => (w.refs.getD k none).map (·, t, xs)] }
  | .finish j _, r, w =>
    match r.2, w.infos[j]? with
    | some y, some (some a) => (fun b => { w with bad := w.bad || !b }) <$> S.outTest w.valid a y
    | _, _ => pure w

def monitor (q : Cli (List Bytes)) (w : Watch) : Env M Leak (q.Ans Leak × Watch) := do
  let r ← call (RG := Cli.Ans Leak) q
  (r, ·) <$> alone (hon (S.notice q r w))

def watched (h : ∀ q : Cli (List Bytes), σ → Comp Q R (q.Ans Leak × σ)) (q : Cli (List Bytes))
    (s : Watch × σ) : Comp Q R (q.Ans Leak × Watch × σ) := do
  let o ← h q s.2
  (fun w => (o.1, w, o.2)) <$> S.notice q o.1 s.1

/-- Whether an accepted output failed the test. -/
def flag (A : Env M Leak α) : Env M Leak Bool := (·.2.bad) <$> wrap S.monitor A {}

theorem serve_flag (h : ∀ q : Cli (List Bytes), σ → Comp Q R (q.Ans Leak × σ)) (A : Env M Leak α)
    (s : σ) : Prod.fst <$> serve h (S.flag A) s = (·.2.1.bad) <$> serve (S.watched h) A ({}, s) := by
  rw [flag, serve_map, serve_wrap_of _ _ (S.watched h), Functor.map_map, Functor.map_map]
  intro q s; simp [monitor, watched]

theorem qb_test {c} (hc : ∀ pk r t x, (S.fn pk r t x).QBound c) (v a y) :
    (S.outTest v a y).QBound (S.nOut * c) := by
  unfold outTest; split
  · split_ifs with h
    · exact .pure ..
    · refine (cost_every (n := c) fun d hd => ?_).mono (Nat.mul_le_mul_right _ (by simp; omega))
      obtain ⟨io, -, rfl⟩ := List.mem_map.1 hd
      exact (hc ..).map _
  · exact .pure ..

theorem envBound_flag {A : Env M Leak α} {qH qL qS qF c} (h : EnvBound A qH qL qS qF)
    (hc : ∀ pk r t x, (S.fn pk r t x).QBound c) :
    EnvBound (S.flag A) (qH + S.nOut * c * qF) qL qS qF := by
  have k : ∀ (w : Cli (List Bytes) → ℕ) n, Calls A w n → Calls (S.flag A) w n := fun w n a =>
    (Calls.wrap (fun q s => (Calls.call w q).bind fun _ => (Calls.alone _ _).map _) a _).map _
  refine ⟨(Hashes.wrap (w := fun q => S.nOut * c * Cli.wFinish q) (fun q s => ?_) h.hash
    (h.finish.smul _) _).map _, k _ _ h.load, k _ _ h.start, k _ _ h.finish⟩
  refine ((Hashes.call q).bind fun r => (Hashes.hon (n := S.nOut * c * Cli.wFinish q) ?_).map _).mono
    (by simp)
  rcases q with (_ | _) | _ | _ <;> simp only [notice]
  · exact .pure ..
  · exact .pure ..
  · exact .pure ..
  · split
    · exact ((S.qb_test hc ..).map _).mono (by simp [Cli.wFinish])
    · exact .pure ..

variable {S}

theorem every_true {H : ∀ q, R q} {l : List (Comp Q R Bool)} (h : May H (every l) true) :
    ∀ c ∈ l, May H c true := fun c hc => by
  by_contra n
  exact absurd (every_false hc (fun b hb => by cases b; exacts [rfl, absurd hb n]) _ h) (by simp)

theorem gives_every {H : ∀ q, R q} {ι : Type} {l : List ι} {c : ι → Comp Q R Bool}
    (h : ∀ i ∈ l, Gives H (c i) true) : Gives H (every (l.map c)) true := by
  have := @eval_every Q R ι H l c (fun _ => true) h
  rwa [List.all_eq_true.2 fun _ _ => rfl] at this

theorem agrees_of_test {H} (hl : S.KeyLaws H) {v a y} (h : May H (S.outTest v a y) true) (hy : [] ∉ y) :
    Gives H (S.agrees v ⟨a.1, a.2.1, a.2.2, y⟩) true ∧ (v.lookup a.1).isSome := by
  unfold outTest at h; unfold agrees
  cases e : v.lookup a.1 with
  | none => simp [e, May] at h
  | some pk =>
    simp only [e] at h ⊢
    split_ifs at h with c
    · simp [May] at h
    rw [if_neg fun d => c (.inl d)]
    refine ⟨gives_every fun io m => ?_, rfl⟩
    have := every_true h _ (List.mem_map.2 ⟨io, m, rfl⟩)
    obtain ⟨o, g⟩ := hl.fn pk a.1 a.2.1 io.1
    simp only [May, Gives, eval_map, g, PMF.pure_map, PMF.mem_support_pure_iff] at this ⊢
    cases o with
    | none => exact absurd (List.of_mem_zip m).2 (by simp at this; rwa [this])
    | some o => simp at this; simp [this]

/-- Every output accepted from a session under `H` is non-empty. -/
def Fine (S : Scheme Q R Leak) (H : ∀ q, R q) (st : S.St) : Prop :=
  ∀ resp l y st', May H (S.finalize st resp) ((l, some y), st') → [] ∉ y

def Watching (S : Scheme Q R Leak) (H : ∀ q, R q) (s : S.Clients) (w : Watch × S.Clients) : Prop :=
  s = w.2 ∧ w.1.valid = s.valid ∧ w.1.refs = s.keys.map (Option.map S.cref) ∧
    w.1.infos = s.sessions.map (Option.map Prod.fst) ∧ (∀ x, some x ∈ s.sessions → S.Fine H x.2) ∧
    (w.1.bad = false → ∀ a ∈ s.accepted, Gives H (S.agrees s.valid a) true ∧
      (s.valid.lookup a.ref).isSome)

theorem watching_step {H lim} (hl : S.KeyLaws H) (q) (s : S.Clients) (w) (h : S.Watching H s w) :
    Lift (fun o o' => o.1 = o'.1 ∧ S.Watching H o.2 o'.2) 0 ((S.clients lim q s).eval H)
      ((S.watched (S.clients lim) q w).eval H) := by
  obtain ⟨w, _⟩ := w
  obtain ⟨rfl, hv, hr, hi, hf, hb⟩ := h
  dsimp only at hv hr hi hb
  rw [watched, eval_bind, ← PMF.bind_pure ((S.clients lim q s).eval H)]
  conv => enter [4]; rw [PMF.bind_pure]
  refine Lift.bind_same _ fun o ho => Lift.of_forall fun a ha b hb' => ?_
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
  simp only [eval_map, PMF.mem_support_map_iff] at hb'
  obtain ⟨w', hw, rfl⟩ := hb'
  refine ⟨rfl, rfl, ?_⟩
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [clients, notice] at ho hw
  · simp at ho hw; obtain ⟨l, k, -, rfl⟩ := ho; subst hw
    refine ⟨by cases k <;> simp [hv], by simp [hr], hi, hf, fun n a m => ?_⟩
    obtain ⟨g, e⟩ := hb n a m
    obtain ⟨pk', e⟩ := Option.isSome_iff_exists.1 e
    simp only [agrees, e, lookup_append_of e] at g ⊢
    exact ⟨g, rfl⟩
  · split_ifs at ho <;> simp at ho hw
    · obtain ⟨l, k, -, rfl⟩ := ho; subst hw; exact ⟨hv, by simp [hr], hi, hf, hb⟩
    · subst ho hw; exact ⟨hv, by simp [hr], hi, hf, hb⟩
  · simp only [pure_def, eval_pure, PMF.mem_support_pure_iff] at hw; subst hw
    split at ho <;> simp at ho
    · rename_i ck e
      obtain ⟨l, o, m, rfl⟩ := ho
      refine ⟨hv, hr, ?_, fun x hx => ?_, hb⟩
      · cases o <;> simp [hi, hr, e]
      · rcases List.mem_append.1 hx with hx | hx
        · exact hf x hx
        · obtain _ | ⟨req, st⟩ := o <;> simp at hx
          subst hx
          exact fun resp l' y st' m' => (hl.outs _ _ _ _ _ _ (by simpa [May] using m) _ _ _ _ m').2
    · subst ho
      refine ⟨hv, hr, by simp [hi], fun x hx => hf x (by simpa using hx), hb⟩
  · split at ho
    · rename_i a st e
      split_ifs at ho <;> simp at ho
      · subst ho; simp at hw; subst hw; exact ⟨hv, hr, hi, hf, hb⟩
      obtain ⟨l, y, st', m, rfl⟩ := ho
      replace m : May H (S.finalize st r) ((l, y), st') := by simpa [May] using m
      have i : w.infos[j]? = some (some a) := by simp [hi, e]
      have hi' : w.infos = (s.sessions.set j (some (a, st'))).map (Option.map Prod.fst) := by
        rw [List.map_set, ← hi]
        obtain ⟨lt, i⟩ := List.getElem?_eq_some_iff.1 i
        simp [← i]
      have hf' : ∀ x, some x ∈ s.sessions.set j (some (a, st')) → S.Fine H x.2 := fun x hx => by
        rcases List.mem_or_eq_of_mem_set hx with hx | hx
        · exact hf x hx
        · cases hx
          exact fun _ _ _ _ m' => by simpa using hl.once _ _ _ _ m _ _ _ m'
      cases y with
      | none => simp at hw; subst hw; exact ⟨hv, hr, hi', hf', by simpa using hb⟩
      | some y =>
        simp only [i, eval_map, PMF.mem_support_map_iff] at hw
        obtain ⟨b, mb, rfl⟩ := hw
        refine ⟨hv, hr, hi', hf', fun n a' m' => ?_⟩
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at n
        rcases List.mem_append.1 m' with m' | m'
        · exact hb n.1 a' m'
        · obtain rfl : a' = _ := by simpa using m'
          exact agrees_of_test hl (hv ▸ n.2 ▸ mb)
            (hf (a, st) (List.mem_of_getElem? e) _ _ _ _ m)
    · simp at ho; subst ho; simp at hw; subst hw; exact ⟨hv, hr, hi, hf, hb⟩

theorem pr_false (p : PMF Bool) : p false = Pr p (· = false) := by
  rw [Pr_eq_tsum, tsum_eq_single false] <;> simp

theorem verifAdv_le_flag (hM : M.Pointwise ok) (hl : ∀ H, ok H → S.KeyLaws H) (lim : ℕ∞)
    (A : Env M Leak α) : S.verifAdv lim A ≤ S.withClients lim (S.flag A) true := by
  rw [verifAdv, withClients, serve_flag, pr_false, ← pr_true_eq]
  refine (judge_le hM S.Watching (fun H o q s w => watching_step (hl H o) q s w) A
    (K := fun o => every (o.2.accepted.map (S.agrees o.2.valid)))
    (K' := fun o => .pure o.2.1.bad) (s := {}) (s' := ({}, {})) (E := (· = false)) (E' := (· = true))
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, by simp, by simp⟩) fun H o a s w h => ?_ :)
  cases e : w.1.bad
  · rw [gives_every fun a m => (h.2.2.2.2.2 e a m).1]; simp
  · exact (Pr_le_one ..).trans (by simp)

theorem uniqAdv_le_verif (hM : M.Pointwise ok) (hl : ∀ H, ok H → S.KeyLaws H) (lim : ℕ∞)
    (A : Env M Leak α) : S.uniqAdv lim A ≤ S.verifAdv lim A := by
  rw [uniqAdv, verifAdv, pr_false]
  refine avg_le hM fun H o τ e t => ?_
  refine le_trans ?_ (congrArg (Pr · _) (at_run_bind_hon H e t _
    fun o : α × S.Clients => every (o.2.accepted.map (S.agrees o.2.valid)))).ge
  classical
  rw [pr_bind_ex, pr_eq_ex]
  refine ex_mono _ fun s _ => ?_
  split_ifs with c
  swap; · exact zero_le
  refine (Pr_true _).ge.trans (Pr_mono _ fun b hb _ => ?_)
  cases b; · rfl
  obtain ⟨a, ma, a', ma', e1, e2, x, y, y', m, m', ne⟩ := c
  have k : ∀ a ∈ s.2.accepted, ∀ y, (x, y) ∈ a.inputs.zip a.outputs → ∃ pk,
      s.2.valid.lookup a.ref = some pk ∧ Gives H (S.fn pk a.ref a.tag x) (some y) := by
    intro a ma y m
    have := every_true hb _ (List.mem_map.2 ⟨a, ma, rfl⟩)
    unfold agrees at this
    split at this
    · rename_i pk e
      split_ifs at this
      · simp [May] at this
      have := every_true this _ (List.mem_map.2 ⟨_, m, rfl⟩)
      obtain ⟨v, g⟩ := (hl H o).fn pk a.ref a.tag x
      simp only [May, eval_map, g, PMF.pure_map, PMF.mem_support_pure_iff] at this
      exact ⟨pk, e, by rwa [← of_decide_eq_true this.symm]⟩
    · simp [May] at this
  obtain ⟨pk, l, g⟩ := k a ma y m
  obtain ⟨pk', l', g'⟩ := k a' ma' y' m'
  rw [← e1, l] at l'; cases l'
  rw [← e1, ← e2, Gives, g] at g'
  have : some y ∈ (PMF.pure (some y')).support := g' ▸ by simp
  exact absurd (by simpa using this) ne

variable {X : S.ClientSim}

def Calm (X : S.ClientSim) (H : ∀ q, R q) (w : Watch × SimCanon X) : Prop :=
  w.1.valid = w.2.tbl.map (fun x => (x.1, x.2.1)) ∧ w.1.refs = w.2.refs ∧
    w.1.infos = w.2.sessions.map (Option.map Prod.fst) ∧ S.Valid H w.2.tbl ∧
    (∀ x, some x ∈ w.2.sessions → x.1 = (S.cref x.2.1.1, x.2.1.2) ∧
      (∃ pk, w.2.tbl.lookup x.1.1 = some (pk, x.2.1.1)) ∧ XFine H x.2.1.2.2.length x.2.2 ∧
      x.2.1.2.2.length ≤ S.nOut) ∧ w.1.bad = false

theorem calm_step {H lim} (hl : S.KeyLaws H) (hX : SimLaws X H) (hN : X.Names H) (hW : X.Width H)
    (q) (w) (h : Calm X H w) (o) (ho : May H (S.watched (simCanon X true lim) q w) o) :
    Calm X H o.2 := by
  obtain ⟨w, s⟩ := w
  obtain ⟨hv, hr, hi, hV, hf, hb⟩ := h
  dsimp only at hv hr hi hV hf hb
  simp only [May, watched, eval_bind, eval_map, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at ho
  obtain ⟨o, ho, w', hw, rfl⟩ := ho
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;>
    simp only [simCanon, canon, notice] at ho hw
  · obtain ⟨⟨l, k⟩, g⟩ := hl.validate pk r
    simp [g, PMF.pure_map] at ho hw; subst ho hw
    refine ⟨by cases k <;> simp [hv], by simp [hr], hi, fun x hx => ?_, fun x hx => ?_, hb⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact hV x hx
      · cases k <;> simp at hx
        subst hx; exact ⟨rfl, r, l, g⟩
    · obtain ⟨a, ⟨p, b⟩, c⟩ := hf x hx
      exact ⟨a, ⟨p, lookup_append_of b⟩, c⟩
  · split_ifs at ho <;> simp at ho hw
    · obtain ⟨l, k, -, rfl⟩ := ho; subst hw; exact ⟨hv, by simp [hr], hi, hV, hf, hb⟩
    · subst ho hw; exact ⟨hv, by simp [hr], hi, hV, hf, hb⟩
  · simp only [pure_def, eval_pure, PMF.mem_support_pure_iff] at hw; subst hw
    split at ho
    · rename_i ck e
      rw [eval_map, eval_simBl, PMF.map_comp, PMF.mem_support_map_iff] at ho
      obtain ⟨⟨l, u⟩, m, rfl⟩ := ho
      obtain ⟨y, e0, rfl⟩ := Option.map_eq_some_iff.1 e
      clear e
      obtain ⟨ρ, e, e'⟩ := Option.bind_eq_some_iff.1 e0
      have c : S.cref y.2 = ρ := (hV _ (mem_of_lookup e')).1
      refine ⟨hv, hr, ?_, hV, fun x hx => ?_, hb⟩
      · cases u <;> simp [hi, hr, c] ; simpa using e
      · rcases List.mem_append.1 hx with hx | hx
        · exact hf x hx
        · obtain _ | ⟨req, st⟩ := u <;> simp at hx
          subst hx
          exact ⟨rfl, ⟨y.1, c ▸ e'⟩, fun _ _ _ _ m' => by simpa using hX.devs _ _ _ _ _ _ m _ _ _ _ m',
            by simpa using hW _ _ _ _ _ m⟩
    · simp at ho; subst ho
      exact ⟨hv, hr, by simp [hi], hV, fun x hx => hf x (by simpa using hx), hb⟩
  · split at ho
    · rename_i a st e
      obtain ⟨a', st⟩ := st
      split_ifs at ho
      · simp at ho; subst ho; simp at hw; subst hw; exact ⟨hv, hr, hi, hV, hf, hb⟩
      rw [eval_map, eval_finalize hX, PMF.map_comp, PMF.mem_support_map_iff] at ho
      obtain ⟨⟨⟨l, d⟩, st'⟩, m, rfl⟩ := ho
      obtain ⟨e1, ⟨pk, e2⟩, e3, e4⟩ := hf _ (List.mem_of_getElem? e)
      dsimp only at e1 e2 e3 e4
      have i : w.infos[j]? = some (some a) := by simp [hi, e]
      have hi' : w.infos = (s.sessions.set j (some (a, a', st'))).map (Option.map Prod.fst) := by
        rw [List.map_set, ← hi]
        obtain ⟨lt, i⟩ := List.getElem?_eq_some_iff.1 i
        simp [← i]
      have hf' : ∀ x, some x ∈ s.sessions.set j (some (a, a', st')) → x.1 = (S.cref x.2.1.1, x.2.1.2) ∧
          (∃ pk, s.tbl.lookup x.1.1 = some (pk, x.2.1.1)) ∧ XFine H x.2.1.2.2.length x.2.2 ∧
          x.2.1.2.2.length ≤ S.nOut := fun x hx => by
        rcases List.mem_or_eq_of_mem_set hx with hx | hx
        · exact hf x hx
        · cases hx
          exact ⟨e1, ⟨pk, e2⟩, fun _ _ _ _ m' => by simpa using hX.once _ _ _ _ m _ _ _ m', e4⟩
      cases d with
      | none => simp at hw; subst hw; exact ⟨hv, hr, hi', hV, hf', hb⟩
      | some d =>
        simp only [Function.comp, Option.map_some, i, eval_map, PMF.mem_support_map_iff] at hw
        obtain ⟨b, mb, rfl⟩ := hw
        refine ⟨hv, hr, hi', hV, hf', ?_⟩
        have lk : w.valid.lookup a.1 = some pk := by
          rw [hv, lookup_map (fun y : Bytes × S.CK => y.1), e2]; rfl
        obtain ⟨c, r', l', g⟩ := hV _ (mem_of_lookup e2)
        subst e1
        rw [simOuts_exact (e3 _ _ _ _ m), outTest, lk] at mb
        dsimp only at mb
        rw [if_neg (by simp [exactOut, e4]), gives_every] at mb
        · simp at mb; simp [hb, mb]
        · rintro ⟨x, y⟩ mz
          have : y = fnAt X H a'.1 X.one a'.2.1 x := by
            rw [exactOut, List.zip_map_right] at mz
            obtain ⟨⟨x1, x2⟩, m1, m2⟩ := List.mem_map.1 mz
            cases m2
            rw [List.zip_eq_zipWith, List.zipWith_self] at m1
            obtain ⟨z, -, m1⟩ := List.mem_map.1 m1
            cases m1; rfl
          have dt := hX.det a'.1 X.one a'.2.1 x
          rw [Gives, eval_map, ← hN.full pk r' l' a'.1 (by rw [show (S.validate pk r').eval H = _ from g]; simp),
            dt.choose_spec, PMF.pure_map, this, fnAt, dif_pos dt]
          simp
    · simp at ho; subst ho; simp at hw; subst hw; exact ⟨hv, hr, hi, hV, hf, hb⟩

theorem flag_canon (hM : M.Pointwise ok) (hl : ∀ H, ok H → S.KeyLaws H)
    (hX : ∀ H, ok H → SimLaws X H ∧ X.Names H ∧ X.Width H) (lim : ℕ∞) (A : Env M Leak α) :
    (S.simulated X true).withCanon lim (S.flag A) true = 0 := by
  rw [withCanon_sim, serve_flag, ← pr_true_eq, run_map', Pr_map]
  exact inv_zero hM (Calm X)
    (fun H o => calm_step (hl H o) (hX H o).1 (hX H o).2.1 (hX H o).2.2) A
    (fun _ _ => ⟨rfl, rfl, rfl, by simp [Valid], by simp, rfl⟩) fun _ _ o h => by simp [h.2.2.2.2.2]

end Sylvanite.Final.Scheme
