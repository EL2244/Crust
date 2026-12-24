import Refine.Nunatak.Proof.Game.Since
import Refine.Nunatak.Proof.Game.Read
/-! # E₁'s calls against the model's parties, in lockstep with alone -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

variable {c : Corruption} {K : Keys} {p : Party} (S : ℕ → Signer → Prop) (N₀ : Notes) (st₀ : MState)
variable (mac : Mac) (honest : Honest c p)

/-- Attempts ready to start, each on its own idle and unspent nonce, under the roles ρ. -/
def Ready (n : Note) (ρ : nunatak.Roles) (l : List ℕ) : Prop := l.Nodup ∧ (l.map (n.attempts[·]!.nonce)).Nodup ∧
  ∀ t ∈ l, t < n.attempts.length ∧ n.attempts[t]!.used = false ∧ n.spent t = false ∧ n.busy t = false ∧ n.roles t = some ρ
/-- p has used no attempt since N₀. -/
def Still (p : Party) (N₀ N : Notes) : Prop := (N.party p).attempts = (N₀.party p).attempts
/-- The attempts that p has used since N₀ are in flight. -/
def Lifted (p : Party) (N₀ N : Notes) : Prop := ∀ t, Taken (N₀.party p) (N.party p) t → Flying (N.party p) t
theorem Still.not_taken {N₀ N : Notes} (h : Still p N₀ N) (t : ℕ) : ¬ Taken (N₀.party p) (N.party p) t := fun x => by
  have := x.2.2; rw [h, x.2.1] at this; cases this
theorem still_plain (p : Party) (N₀ : Notes) (w) : Plain w fun N _ => Still p N₀ N :=
  ⟨fun _ _ _ a i => (a.party p).1.trans i, fun _ _ _ _ => id⟩
/-- The state inside a set of starts, on the session z. -/
def Starting (A : Prop) (z : Session) (l : List ℕ) (N : Notes) (st : MState) : Prop :=
  Since c K p A z.msg S N₀ st₀ N st ∧ Sound p (N.party p) N.names st ∧ z.width ≠ 0 ∧
    (∃ z', (N.party p).session = some z' ∧ z'.msg = z.msg ∧ z'.roles = z.roles ∧ z'.width = z.width) ∧ Ready (N.party p) z.roles l ∧
    Lifted p N₀ N

/-- The state between the items of a call, on the session z. -/
def Going (A : Prop) (z : Session) (N : Notes) (st : MState) : Prop :=
  Since c K p A z.msg S N₀ st₀ N st ∧ Sound p (N.party p) N.names st ∧
    ∃ z', (N.party p).session = some z' ∧ z'.msg = z.msg ∧ z'.roles = z.roles ∧ z'.width = z.width

theorem spent_of_placed {n : Note} {M st t m r k i} (P : Placed p n M st t m r k i) : n.spent t = m.spent := by
  show (n.nonces[n.attempts[t]!.nonce]?).elim true (·.spent) = m.spent; rw [P.note]; rfl
theorem busy_of_placed {n : Note} {M st t m r k i} (P : Placed p n M st t m r k i) : n.busy t = m.busy := by
  show (n.nonces[n.attempts[t]!.nonce]?).elim true (·.busy) = m.busy; rw [P.note]; rfl
theorem mem_names_of_find {M : Names} {st : MState} {id : Name} {x} (n : Sound p (N₀.party p) M st)
    (f : st.find (M.attempt id) = some x) : id ∈ M.attempts := by
  have := (List.getElem?_eq_some_iff.1 (find_iff.1 f).1).1
  rw [← n.names.2.2.2.2.2] at this
  exact List.idxOf_lt_length_iff.1 this

theorem use_nonces (n : Note) (t : ℕ) :
    (n.use t).nonces = n.nonces.modify n.attempts[t]!.nonce ({ · with busy := true }) := by
  show n.nonces.modify ((n.use t).attempts[t]!.nonce) _ = _
  rw [use_nonce]
/-- Marking an attempt used changes no spent mark. -/
theorem use_spent (n : Note) (t u : ℕ) : (n.use t).spent u = n.spent u := by
  simp only [Note.spent, use_nonce, use_nonces, List.getElem?_modify]
  split <;> cases n.nonces[n.attempts[u]!.nonce]? <;> rfl
theorem use_busy_ne (n : Note) {t u : ℕ} (h : n.attempts[u]!.nonce ≠ n.attempts[t]!.nonce) : (n.use t).busy u = n.busy u := by
  simp only [Note.busy, use_nonce, use_nonces, List.getElem?_modify, if_neg (Ne.symm h)]
  cases n.nonces[n.attempts[u]!.nonce]? <;> rfl
theorem use_used_ne (n : Note) {t u : ℕ} (h : u ≠ t) : (n.use t).attempts[u]!.used = n.attempts[u]!.used := by
  rw [use_get, if_neg (fun x => h x.1)]
theorem use_used (n : Note) {t : ℕ} (h : t < n.attempts.length) : (n.use t).attempts[t]!.used = true := by
  rw [use_get, if_pos ⟨rfl, h⟩]
theorem map_id_modify {l : List NonceNote} {a : ℕ} {g : NonceNote → NonceNote} (hg : ∀ m, (g m).id = m.id) :
    (l.modify a g).map (·.id) = l.map (·.id) := by
  refine List.ext_getElem (by simp) fun x y z => ?_
  simp only [List.getElem_map, List.getElem_modify]
  split <;> simp [hg]
theorem grows_use (n : Note) (t : ℕ) (f : Note → Note) (hf : ∀ n, (f n).batches = n.batches ∧ (f n).attempts = n.attempts ∧
    (f n).nonces = n.nonces) : Grows n (f (n.use t)) := by
  obtain ⟨a, b, d⟩ := hf (n.use t)
  refine ⟨a, ?_, fun u x => ?_, fun u x => ?_, ?_⟩
  · rw [b]
    refine List.ext_getElem (by simp) fun x y z => ?_
    simp only [List.getElem_map, Note.use, mark_attempts, List.getElem_modify]
    split <;> rfl
  · rw [show (f (n.use t)).attempts[u]! = (n.use t).attempts[u]! by rw [b], use_get]; split <;> simp_all
  · rw [show (f (n.use t)).spent u = (n.use t).spent u by simp [Note.spent, b, d], use_spent]; exact x
  · rw [d, use_nonces]; exact map_id_modify fun _ => rfl

include honest
/-- One start of a set. -/
theorem both_startOne {A : Prop} (hA : A) (z : Session) (t : ℕ) (rest : List ℕ) (done : List Bytes) :
    Both c K (startOne mac p z.msg t) (Starting S N₀ st₀ (c := c) (K := K) (p := p) A z (t :: rest))
      fun e N st => match e with
        | .ok _ => Starting S N₀ st₀ (c := c) (K := K) (p := p) A z rest N st
        | .error _ => False := by
  refine Both.of_eq fun N s₁ s₂ l i => ?_
  obtain ⟨sn, snd, w, ⟨z', hz, e₁, e₂, e₃⟩, rd, lifted⟩ := i
  obtain ⟨lt, unused, sp, bs, ro⟩ := rd.2.2 t (by simp)
  obtain ⟨m, r, k, i, P⟩ := snd.placed lt
  have first : z.roles.first.val = p := by
    have := (snd.session z' hz).2.1; rw [if_neg (by rw [e₃]; exact w), e₂] at this; exact this
  have mr : m.roles = z.roles := Option.some.inj (P.roles.1.symm.trans ro)
  have k1 : k.roles (roleOf 0) = p := by
    have x := P.roles.2.1; rw [mr] at x
    exact Fin.ext (x.2.1.symm.trans first)
  obtain rfl : i = 0 := signer_unique P.roles.2.2.2 k1
  have h₁ : r.message 0 = none := P.used unused
  have ms : m.spent = false := (spent_of_placed P).symm.trans sp
  have mb : m.busy = false := (busy_of_placed P).symm.trans bs
  obtain ⟨h₂, h₃⟩ := P.spent ms
  have h₃ := h₃ mb
  have f₁ : s₁.find (N.names.attempt ((N.party p).id t)) = some (r, k) := (l.find _).trans P.find
  have hc : ¬ c.At k.roles (roleOf 0) := fun x => honest ⟨x.1, by rw [← k1, ← x.2]; simp [Corruption.role]⟩
  have E₂ := startOne_eq (mac := mac) (msg := z.msg) (⟨P.find, k1, hc, fun _ _ => rfl⟩ : Answers (model c K) c K p N s₂ t r k 0)
    h₁ h₂ h₃
  refine ⟨_, _, startOne_eq (Answers.alone f₁ k1) h₁ h₂ h₃, E₂, rfl, l.put _ _ _ _ _, fun _ => ?_⟩
  have fine := startOut_fine (mac := mac) (c' := c) (K := K) snd hz lt unused (ro.trans (congrArg some e₂.symm)) P h₂ h₃
  rw [e₁] at fine
  have ids := (mem_names_of_find (N₀ := N) snd P.find)
  set n' : Note := Note.onSteps { (N.party p).use t with made := min ((N.party p).made + 1) (2 ^ 64 - 1) }
    (· ++ [.started t (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++
      step1 (K.at r k) (N.linkAt mac p t) (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg))]) with hn'
  have np : (startOut mac c K p r k N s₂ z.msg t).1.2.party p = n' := by simp [startOut, n']
  have na : n'.attempts = ((N.party p).use t).attempts := rfl
  have nb : n'.batches = (N.party p).batches := rfl
  have nsp (u : ℕ) : n'.spent u = ((N.party p).use t).spent u := rfl
  have nbs (u : ℕ) : n'.busy u = ((N.party p).use t).busy u := rfl
  have nro (u : ℕ) : n'.roles u = (N.party p).roles u := (show n'.roles u = ((N.party p).use t).roles u from rfl).trans (use_roles _ t u)
  show Starting S N₀ st₀ (c := c) (K := K) (p := p) A z rest (startOut mac c K p r k N s₂ z.msg t).1.2
    (startOut mac c K p r k N s₂ z.msg t).2
  refine ⟨?_, fine, w, ⟨{ z' with steps := z'.steps ++ [.started t (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++
    step1 (K.at r k) (N.linkAt mac p t) (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg))] }, by simp [startOut, Note.onSteps, Note.inSession, Note.use, Note.mark,
    Notes.upd, Notes.seal, hz], e₁, e₂, e₃⟩, ?_, fun u x => ?_⟩
  · have msgl : z.msg.length < 2 ^ 30 := e₁ ▸ (sn.links.shaped p z' hz).1
    have hc2 : ∀ x, x ∈ (if c.At k.roles 2 then [(z.msg, (none : Option Sig))] else []) → x = (z.msg, none) ∧ c.At k.roles 2 := by
      intro x hx; split at hx
      · rename_i y; simp at hx; exact ⟨hx, y⟩
      · simp at hx
    have told : Told "1" (body1 (r.eta 0, (r.tag 0).2.2)) z.msg
        { r with message := update r.message 0 (some z.msg), sent1 := some (r.eta 0, (r.tag 0).2.2) } (k.serve 0
          (some (N.names.attempt ((N.party p).id t)))) :=
      ⟨fun _ => ⟨by simp, _, rfl, rfl⟩, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    refine sn.put (t := t) (i := 0)
      (r' := { r with message := update r.message 0 (some z.msg), sent1 := some (r.eta 0, (r.tag 0).2.2) })
      (k' := k.serve 0 (some (N.names.attempt ((N.party p).id t))))
      (N' := (startOut mac c K p r k N s₂ z.msg t).1.2) lt P.find ⟨m, List.mem_of_getElem? P.note, P.nonce⟩ k1 P.roles.2.2.1
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩, fun x => absurd h₁ (by simpa using x), fun _ => ⟨by simp, rfl⟩,
        fun _ => rfl, id, fun _ => rfl, fun _ x => x⟩
      ⟨by simp [NonceRec.serve], rfl⟩ ⟨by simp, rfl, fun x => by cases x⟩ (fun m' x => ?_) (fun p' d => ?_) ⟨rfl, rfl⟩
      ?_ (fun u x => ?_) (fun e x => ?_) ?_ _ (fun x hx => ?_)
    · simp at x; exact .inr ⟨hA, x.symm, lt, unused, by rw [np, na, use_used _ lt]⟩
    · simp [startOut, upd_party_ne _ _ _ d]
    · rw [np]; exact grows_use _ t (fun n => Note.onSteps { n with made := min ((N.party p).made + 1) (2 ^ 64 - 1) } _) fun _ => ⟨rfl, rfl, rfl⟩
    · rw [np] at x
      obtain ⟨w', hw, e⟩ := x
      rw [hn'] at hw
      simp only [Note.steps, Note.onSteps, Note.inSession, use_session, hz, Option.elim, Option.map_some] at hw
      rcases List.mem_append.1 hw with y | y
      · exact .inl ⟨w', by simpa [Note.steps, hz] using y, e⟩
      · obtain rfl := List.mem_singleton.1 y
        obtain rfl : t = u := Option.some.inj e
        exact .inr ⟨hA, lt, unused, by rw [np, na, use_used _ lt]⟩
    · simp only [startOut, upd_sealed, seal_sealed, List.mem_cons] at x
      rcases x with rfl | x
      · exact .inr ⟨((N.party p).id t).2, z.msg, _, _, _, ids, find_put P.find rfl, msgl, rfl, told⟩
      · exact .inl x
    · intro z'' hz''
      rw [np] at hz''
      rw [hn'] at hz''
      simp only [Note.onSteps, Note.inSession, use_session, hz, Option.map_some] at hz''
      obtain rfl := Option.some.inj hz''
      refine ⟨e₁ ▸ msgl, fun u hu t' ht' => ?_⟩
      rw [np, show n'.id t' = (N.party p).id t' from (show n'.id t' = ((N.party p).use t).id t' from rfl).trans (use_id _ t t')]
      rcases List.mem_append.1 hu with y | y
      · exact (sn.links.shaped p z' hz).2 u y t' ht'
      · obtain rfl := List.mem_singleton.1 y
        obtain rfl : t = t' := Option.some.inj ht'
        exact ⟨step1 (K.at r k) (N.linkAt mac p t) (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg), by simp [step1],
          by rw [e₁]⟩
    · obtain ⟨rfl, y⟩ := hc2 x hx
      refine ⟨N.names.attempt ((N.party p).id t), _, _, find_put (more := []) P.find rfl, fun i hi => ?_, fun σ h => by cases h⟩
      fin_cases i
      · simp
      · exact absurd y hi
  · refine ⟨(List.nodup_cons.1 rd.1).2, ?_, fun u hu => ?_⟩
    · have := (List.nodup_cons.1 rd.2.1).2
      rw [np, na]; simpa only [use_nonce] using this
    · have ne : u ≠ t := fun x => (List.nodup_cons.1 rd.1).1 (x ▸ hu)
      have nn : (N.party p).attempts[u]!.nonce ≠ (N.party p).attempts[t]!.nonce := fun x =>
        (List.nodup_cons.1 rd.2.1).1 (List.mem_map.2 ⟨u, hu, x⟩)
      obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := rd.2.2 u (List.mem_cons_of_mem _ hu)
      rw [np]
      refine ⟨by rw [na, use_length]; exact a₁, by rw [na, use_used_ne _ ne]; exact a₂, by rw [nsp, use_spent]; exact a₃,
        by rw [nbs, use_busy_ne _ nn]; exact a₄, by rw [nro]; exact a₅⟩
  · rw [np] at x ⊢
    have st : n'.steps = z'.steps ++ [.started t (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg ++
        step1 (K.at r k) (N.linkAt mac p t) (header ((N.party p).id t).1 ((N.party p).id t).2 z.msg))] := by
      simp only [hn', Note.steps, Note.onSteps, Note.inSession, use_session, hz, Option.elim, Option.map_some]
    by_cases e : u = t
    · subst e; exact ⟨_, by rw [st]; exact List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    · obtain ⟨v, hv, y⟩ := lifted u ⟨x.1, x.2.1, by rw [← use_used_ne _ e, ← na]; exact x.2.2⟩
      exact ⟨v, st ▸ List.mem_append_left _ (by simpa [Note.steps, hz] using hv), y⟩

include honest in
theorem both_starts {A : Prop} (hA : A) (z : Session) (l : List ℕ) :
    Both c K (l.mapM (startOne mac p z.msg))
      (Starting S N₀ st₀ (c := c) (K := K) (p := p) A z l) fun e N st => match e with
        | .ok out => Starting S N₀ st₀ (c := c) (K := K) (p := p) A z [] N st ∧ out.length = l.length
        | .error _ => False := by
  have := Both.mapM (c := c) (K := K) (f := startOne mac p z.msg) l
    (fun rest done N st => Starting S N₀ st₀ (c := c) (K := K) (p := p) A z rest N st ∧ done.length + rest.length = l.length)
    (fun e N st => match e with
      | .ok out => Starting S N₀ st₀ (c := c) (K := K) (p := p) A z [] N st ∧ out.length = l.length
      | .error _ => False)
    (fun a rest done => Both.assume (done.length + (a :: rest).length = l.length) (fun _ _ x => x.2) fun len =>
      (both_startOne S N₀ st₀ mac honest hA z a rest done).mono (fun _ _ x => x.1) fun e _ _ x => by
        cases e
        exacts [x, ⟨x, by simp at len ⊢; omega⟩]) (fun _ _ _ x => x)
    (fun _ => forged_plain.startOne mac p _ _ |>.mono (fun N n x => ⟨Nat.zero_le _, x⟩) fun _ _ => id) []
  simp only [List.nil_append, bind_pure] at this
  exact this.mono (fun _ _ x => ⟨x, by simp⟩) fun _ _ _ x => x
omit honest in
theorem picks_ready (n : Note) (s : Session) : Ready n s.roles (picks n s) ∧ (s.width = 0 → picks n s = []) := by
  unfold picks Ready
  generalize hk : n.attempts.length = k
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨a, b, d⟩, e⟩ := ih
    rw [List.range_succ, List.foldl_concat]
    split
    · rename_i x
      refine ⟨⟨List.nodup_append.2 ⟨a, by simp, fun u hu v hv y => ?_⟩, ?_, fun t ht => ?_⟩, fun w => by omega⟩
      · obtain rfl : v = k := by simpa using hv
        exact absurd (d u hu).1 (by omega)
      · rw [List.map_append]
        refine List.nodup_append.2 ⟨b, by simp, fun u hu v hv y => ?_⟩
        obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
        obtain rfl : v = n.attempts[k]!.nonce := by simpa using hv
        exact x.2.2.2.2.2.2 u' hu' y
      · rcases List.mem_append.1 ht with y | y
        · exact ⟨(d t y).1.trans (Nat.lt_succ_self _), (d t y).2⟩
        · obtain rfl : t = k := by simpa using y
          exact ⟨Nat.lt_succ_self _, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2.1⟩
    · exact ⟨⟨a, b, fun t ht => ⟨(d t ht).1.trans (Nat.lt_succ_self _), (d t ht).2⟩⟩, e⟩
theorem both_startSet {A : Prop} (z : Session) (hA : z.width ≠ 0 → A) :
    Both c K (startSet mac p) (fun N st => Going S N₀ st₀ (c := c) (K := K) (p := p) A z N st ∧ Still p N₀ N)
      fun e N st => match e with
      | .ok out => Going S N₀ st₀ (c := c) (K := K) (p := p) A z N st ∧ Lifted p N₀ N ∧ (out = [] → Still p N₀ N)
      | .error _ => False := by
  have none {N st} (i : Going S N₀ st₀ (c := c) (K := K) (p := p) A z N st ∧ Still p N₀ N) :
      Going S N₀ st₀ (c := c) (K := K) (p := p) A z N st ∧ Lifted p N₀ N ∧ (([] : List Bytes) = [] → Still p N₀ N) :=
    ⟨i.1, fun t x => (i.2.not_taken t x).elim, fun _ => i.2⟩
  refine Both.readMe fun n => ?_
  split
  · exact Both.pure _ fun _ _ i => none i.2
  rename_i s hs
  refine Both.ite _ (fun _ => Both.pure _ fun _ _ i => none i.2) fun _ => ?_
  refine Both.assume (s.msg = z.msg ∧ s.roles = z.roles ∧ s.width = z.width) (fun N _ ⟨e, ⟨_, _, z', hz, x⟩, _⟩ => ?_)
    fun ⟨e₁, e₂, e₃⟩ => ?_
  · obtain rfl : z' = s := Option.some.inj (hz.symm.trans (e ▸ hs)); exact x
  by_cases o : picks n s = []
  · rw [o]; exact Both.pure _ fun _ _ i => none i.2
  have w : z.width ≠ 0 := fun w => o ((picks_ready n s).2 (e₃.trans w))
  rw [e₁]
  refine (both_starts S N₀ st₀ mac honest (K := K) (hA w) z (picks n s)).mono (fun N _ ⟨e, ⟨a, b, d⟩, g⟩ =>
    ⟨a, b, w, d, by rw [e, ← e₂]; exact (picks_ready n s).1, fun t x => (g.not_taken t x).elim⟩) fun e N _ x => ?_
  cases e with
  | ok out => exact ⟨⟨x.1.1, x.1.2.1, x.1.2.2.2.1⟩, x.1.2.2.2.2.2, fun y => by
      have := x.2; rw [y] at this; exact absurd (List.length_eq_zero_iff.1 this.symm) o⟩
  | error _ => exact x
omit honest in
/-- The session ends, at any point of a call that began from sound notes. -/
theorem both_end {A msg} (s₀ : Sound p (N₀.party p) N₀.names st₀) {P : Notes → MState → Prop} :
    Both c K (endSession p) (fun N st => Since c K p A msg S N₀ st₀ N st ∧ P N st) fun e N st => e = .ok () ∧
      Since c K p A msg S N₀ st₀ N st ∧ ∃ N₁ st₁, P N₁ st₁ ∧ N = N₁.upd p Note.finish ∧ st = st₁.endSession p :=
  Both.of_eq fun N s₁ s₂ l i => ⟨_, _, sem_endSession _ _ _ _ (alone_abandon K p), sem_endSession _ _ _ _ (model_abandon c K p),
    rfl, l.endSession p, fun _ => ⟨rfl, i.1.endSession' s₀, N, s₂, i.2, rfl, rfl⟩⟩
omit honest in
theorem both_endSession : Both c K (endSession p) (Start S N₀ st₀ (c := c) (K := K) (p := p))
    fun _ N st => Since c K p False [] S N₀ st₀ N st ∧ (N.party p).session = none := by
  refine Both.of_eq fun N s₁ s₂ l i => ?_
  obtain ⟨rfl, rfl, snd, lk⟩ := i
  refine ⟨_, _, sem_endSession _ _ _ _ (alone_abandon K p), sem_endSession _ _ _ _ (model_abandon c K p), rfl,
    l.endSession p, fun _ => ⟨?_, by simp⟩⟩
  exact (Since.start (A := False) (msg := []) p S lk).endSession snd
omit honest in
theorem grows_dropPlan (plan) (n : Note) : Grows n (dropPlan plan n) := by
  refine ⟨rfl, rfl, fun _ => id, fun t x => ?_, (mild_dropPlan plan n).2.2⟩
  simp only [Note.spent, dropPlan, List.getElem?_map] at x ⊢
  cases e : n.nonces[n.attempts[t]!.nonce]? with
  | none => rfl
  | some m => rw [e] at x; simp only [Option.map_some, Option.elim] at x ⊢; split; exacts [rfl, x]
omit honest in
theorem both_abandon : Both c K (abandon p) (Start S N₀ st₀ (c := c) (K := K) (p := p)) fun _ N st =>
    ∃ N₁, Since c K p False [] S N₀ st₀ N₁ st ∧ Forgot p N₁ N ∧ (N.party p).session = none ∧
      ∀ t, ¬ Taken (N₀.party p) (N₁.party p) t := by
  refine Both.of_eq fun N s₁ s₂ l i => ?_
  obtain ⟨rfl, rfl, snd, lk⟩ := i
  have g : Grows (N.party p).finish (N.party p).finish.endBatch ∧ (N.party p).finish.endBatch.session = none := by
    unfold Note.endBatch
    dsimp only
    cases (N.party p).finish.working.bind (·.drops)
    · exact ⟨⟨rfl, rfl, fun _ => id, fun _ => id, rfl⟩, rfl⟩
    · exact ⟨(grows_dropPlan _ _).trans ⟨rfl, rfl, fun _ => id, fun _ => id, rfl⟩, rfl⟩
  refine ⟨_, _, sem_abandon _ _ _ _ (alone_abandon K p), sem_abandon _ _ _ _ (model_abandon c K p), rfl,
    l.endSession p, fun _ => ⟨(N.upd p Note.finish).upd p Note.endBatch, ?_, .inr (by rw [upd_upd, upd_upd]; rfl),
      by rw [upd_party, forget_session]; exact g.2, Still.not_taken ?_⟩⟩
  · refine ((Since.start (A := False) (msg := []) p S lk).endSession snd).notes (by rw [upd_party]; exact g.1)
      (fun t ⟨u, hu, _⟩ => ?_) fun z hz => ?_
    · rw [upd_party, Note.steps, g.2] at hu; cases hu
    · rw [upd_party, g.2] at hz; cases hz
  · rw [Still, upd_party, upd_party, (mild_endBatch _).1, finish_attempts]
theorem both_sign (roles ctx m width) (short : m.length < 2 ^ 29) :
    Both c K (sign mac p roles ctx m width) (Start S N₀ st₀ (c := c) (K := K) (p := p)) fun e N st =>
      ∃ N₁, Since c K p True (formatted ctx m) S N₀ st₀ N₁ st ∧ Forgot p N₁ N ∧
      (∀ t, Taken (N₀.party p) (N₁.party p) t → e.toBool = true ∧ N = N₁ ∧ Flying (N.party p) t) ∧ match e with
        | .ok _ => ∀ z ∈ (N.party p).session, z.msg = formatted ctx m
        | .error _ => (N.party p).session = none ∨ (N.party p).session = (N₀.party p).session := by
  let Q (e : Except Abort Bytes) (N : Notes) (st : MState) : Prop := Since c K p True (formatted ctx m) S N₀ st₀ N st ∧
    match e with
    | .ok _ => Lifted p N₀ N ∧ ∀ z ∈ (N.party p).session, z.msg = formatted ctx m
    | .error _ => Still p N₀ N ∧ ((N.party p).session = none ∨ (N.party p).session = (N₀.party p).session)
  refine Both.mono (Q := Q) (Both.start fun s₀ L₀ => ?_) (fun _ _ x => x) fun e N st x => ⟨N, x.1, .inl rfl, ?_⟩
  swap
  · cases e
    exacts [⟨fun t y => (x.2.1.not_taken t y).elim, x.2.2⟩, ⟨fun t y => ⟨rfl, rfl, x.2.1 t y⟩, x.2.2⟩]
  have first (e : Abort) {β : Type} (f : β → Run Bytes) : Both c K (throw e >>= f) (fun N s => N = N₀ ∧ s = st₀) Q :=
    Both.throw e (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨Since.start p _ _ S L₀, rfl, .inr rfl⟩)
  have F := forged_plain
  unfold sign
  dsimp only
  refine Both.ite _ (fun _ => first _ _) fun valid => Both.ite _ (fun _ => first _ _) fun own => ?_
  replace valid := not_not.1 (not_or.1 valid).1
  rw [not_or, not_not] at own
  refine ((both_end S N₀ st₀ (A := True) (msg := formatted ctx m) s₀ (P := fun N s => N = N₀ ∧ s = st₀)).mono
    (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨Since.start p _ _ S L₀, rfl, rfl⟩) fun _ _ _ x => x).bind (fun _ => ?_)
    (fun _ _ _ x => by cases x.1) fun _ => ?_
  swap
  · split_ifs
    · exact Keeps.throw_bind _ _
    · refine (F.change p (by exact fun _ => ⟨rfl, rfl, rfl⟩)).bind fun _ => (F.startSet mac p forged_pays).bind fun _ => ?_
      split_ifs
      exacts [(F.change p (by exact fun _ => ⟨rfl, rfl, rfl⟩)).bind fun _ => Keeps.throw_bind _ _, Keeps.pure _]
  refine Both.ite _ (fun _ => Both.throw _ ?_) fun long => ?_
  · rintro _ _ ⟨-, a, _, _, ⟨rfl, rfl⟩, rfl, -⟩; exact ⟨a, by simp [Still], .inl (by simp)⟩
  let z : Session := ⟨formatted ctx m, width, roles, [], false⟩
  refine Both.bind (Q := fun e N st => e = .ok () ∧ Going S N₀ st₀ (c := c) (K := K) (p := p) True z N st ∧ Still p N₀ N)
    (Both.notes (fun N => (.ok (), N.upd p ({ · with session := some z }))) (fun _ _ _ => rfl) ?_) (fun _ => ?_)
    (fun _ _ _ x => by cases x.1) fun _ => ?_
  · rintro _ _ ⟨-, a, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩
    refine ⟨rfl, ⟨a.notes (f := ({ · with session := some z })) ⟨rfl, rfl, fun _ => id, fun _ => id, rfl⟩ (fun t ⟨u, hu, _⟩ => by simp [Note.steps, z] at hu)
      (fun z' hz' => ?_), ?_, z, by simp, rfl, rfl, rfl⟩, by simp [Still]⟩
    · obtain rfl := Option.some.inj hz'
      exact ⟨by simp only [z, formatted, List.length_cons, List.length_append]; omega, by simp [z]⟩
    · rw [upd_party, upd_names, upd_party]
      refine s₀.ends.finish.session_change rfl fun z' hz' => ?_
      obtain rfl := Option.some.inj hz'
      exact ⟨valid, by simp only [z, own.2, if_false]; exact own.1, by simp⟩
  · refine ((both_startSet S N₀ st₀ mac honest z fun _ => trivial).mono (fun _ _ x => x.2) fun _ _ _ x => x).bind
      (fun items => ?_) (fun _ _ _ x => x.elim) fun _ => ?_
    · refine Both.ite _ (fun none => ?_) fun _ => Both.pure _ fun N s ⟨⟨a, _, z', hz, e, _⟩, b, _⟩ => ⟨a, b, fun y hy => ?_⟩
      · refine Both.bind (Q := fun e N st => e = .ok () ∧ Since c K p True (formatted ctx m) S N₀ st₀ N st ∧
            Still p N₀ N ∧ (N.party p).session = .none)
          (Both.notes (fun N => (.ok (), N.upd p ({ · with session := .none }))) (fun _ _ _ => rfl) fun N s i =>
            ⟨rfl, ?_, by simpa [Still] using i.2.2 none, by simp⟩)
          (fun _ => Both.throw _ fun _ _ x => ⟨x.2.1, x.2.2.1, .inl x.2.2.2⟩) (fun _ _ _ x => by cases x.1)
          fun _ => Keeps.throw_bind _ _
        exact i.1.1.notes (f := ({ · with session := .none })) ⟨rfl, rfl, fun _ => id, fun _ => id, rfl⟩
          (fun t ⟨u, hu, _⟩ => by simp [Note.steps] at hu) fun z' hz' => by cases hz'
      · obtain rfl : z' = y := Option.some.inj (hz.symm.trans hy); exact e
    · split_ifs
      exacts [(F.change p (by exact fun _ => ⟨rfl, rfl, rfl⟩)).bind fun _ => Keeps.throw_bind _ _, Keeps.pure _]
  · refine (F.startSet mac p forged_pays).bind fun _ => ?_
    split_ifs
    exacts [(F.change p (by exact fun _ => ⟨rfl, rfl, rfl⟩)).bind fun _ => Keeps.throw_bind _ _, Keeps.pure _]

/-! ## The items of a reply -/

omit honest in
/-- The step u was taken at position pos from notes between two items. -/
def Pulled (A : Prop) (z : Session) (pos : ℕ) (u : Stage) (N : Notes) (st : MState) : Prop :=
  ∃ N₁ : Notes, N = N₁.taken p pos ∧ (N₁.party p).steps[pos]? = some u ∧ Going S N₀ st₀ (c := c) (K := K) (p := p) A z N₁ st
omit honest in
/-- After an item. -/
def After {α : Type} (A : Prop) (z : Session) (e : Except Abort α) (N : Notes) (st : MState) : Prop :=
  Since c K p A z.msg S N₀ st₀ N st ∧ ∀ a, e = .ok a → Going S N₀ st₀ (c := c) (K := K) (p := p) A z N st
section Notes
omit honest
variable {n : Note} {z : Session} {pos t : ℕ} {u : Stage}
/-- What a change of notes needs for Since. -/
def Moved (n n' : Note) : Prop := Grows n n' ∧ (∀ t, Flying n' t → Flying n t) ∧
  ∀ z' ∈ n'.session, z'.msg.length < 2 ^ 30 ∧ ∀ u ∈ z'.steps, ∀ t ∈ u.attempt, Shaped (n'.id t) z'.msg u
variable (hz : n.session = some z) (hu : z.steps[pos]? = some u)
  (old : z.msg.length < 2 ^ 30 ∧ ∀ u ∈ z.steps, ∀ t ∈ u.attempt, Shaped (n.id t) z.msg u)
include hz hu old
theorem moved_taken : Moved n (n.onSteps (·.set pos .done)) :=
  moved (a := 0) (f := id) hz hu rfl rfl (List.modify_id _ _).symm (fun _ => ⟨rfl, id⟩)
    (by simp [Note.onSteps, Note.inSession, hz]) (.inl rfl) old
theorem moved_mark (t : ℕ) {f : NonceNote → NonceNote} (hf : ∀ m, (f m).id = m.id ∧ (m.spent = true → (f m).spent = true)) :
    Moved n ((n.onSteps (·.set pos .done)).mark t f) :=
  moved hz hu rfl rfl rfl hf (by simp [Note.onSteps, Note.inSession, hz]) (.inl rfl) old
theorem moved_dropStage (w : Stage) : Moved n ((n.onSteps (·.set pos .done)).dropStage w) := by
  unfold Note.dropStage
  cases w.attempt
  exacts [moved_taken hz hu old, moved_mark hz hu old _ fun _ => ⟨rfl, fun _ => rfl⟩]
theorem moved_open {u' : Stage} (h : u'.attempt = u.attempt ∧ ∀ t ∈ u'.attempt, Shaped (n.id t) z.msg u') :
    Moved n (((n.onSteps (·.set pos .done)).drop t).onSteps (·.set pos u')) :=
  moved (f := NonceNote.dropped) hz hu rfl rfl rfl (fun _ => ⟨rfl, fun _ => rfl⟩)
    (by simp [Note.onSteps, Note.inSession, Note.drop, hz]) (.inr h) old
end Notes
omit honest in
theorem first_placed {n M st} {z : Session} {pos t : ℕ} {u} (s : Sound p n M st) (hz : n.session = some z) (hu : z.steps[pos]? = some u)
    (ht : u.attempt = some t) (d : ∀ t log, u ≠ .answered t log) : ∃ m r k, Placed p n M st t m r k 0 ∧
      t < n.attempts.length ∧ Flies p u z.msg (M.attempt (n.id t)) r k ∧ z.width ≠ 0 := by
  obtain ⟨-, b, -, -, g⟩ := s.session z hz
  obtain ⟨l, -, ro, -⟩ := g u (List.mem_of_getElem? hu) t ht
  obtain ⟨m, r, k, i, P⟩ := s.placed l
  have F := (s.flight hz (List.mem_of_getElem? hu) ht P).1
  have k1 : k.roles (roleOf 0) = p := by
    cases u with
    | started => exact F.1
    | opened => exact F.1
    | answered t log => exact (d t log rfl).elim
    | done => exact F.elim
  obtain rfl : i = 0 := signer_unique P.roles.2.2.2 k1
  refine ⟨m, r, k, P, l, F, fun w => ?_⟩
  rw [if_pos w] at b
  have x := P.roles.2.1
  rw [Option.some.inj (P.roles.1.symm.trans ro)] at x
  have k2 : k.roles (roleOf 1) = p := Fin.ext (x.2.2.symm.trans b)
  cases signer_unique k1 k2
theorem honest_at {k : NRec} (h : k.roles (roleOf 0) = p) : ¬ c.At k.roles (roleOf 0) :=
  fun x => honest ⟨x.1, by rw [← h, ← x.2]; simp [Corruption.role]⟩
omit honest in
/-- An item that asks the model nothing, or aborts there. -/
theorem since_quiet {A msg} {N₁ N' : Notes} {st st' : MState} (sn : Since c K p A msg S N₀ st₀ N₁ st)
    (s₀ : Sound p (N₀.party p) N₀.names st₀) (hst : st' = st ∨ st' = st.endSession p)
    (o : ∀ p' ≠ p, N'.party p' = N₁.party p') (a : N'.approvals = N₁.approvals) (b : N'.names = N₁.names)
    (d : N'.link = N₁.link) (e : N'.sealed = N₁.sealed) {n' : Note} (np : N'.party p = n') (m : Moved (N₁.party p) n') :
    Since c K p A msg S N₀ st₀ N' st' :=
  sn.quiet s₀ hst (fun p' x => ⟨o p' x, by rw [a]⟩) ⟨b, d⟩ (np ▸ m.1) (fun t x => .inl (m.2.1 t (np ▸ x))) e (np ▸ m.2.2)
omit honest in
/-- An item on attempt t that moves E₁'s marks in the model and takes no message. -/
theorem since_put {A msg} {N₁ N' : Notes} {st : MState} (sn : Since c K p A msg S N₀ st₀ N₁ st) {t m r k r' k'}
    (l : t < (N₁.party p).attempts.length) (P : Placed p (N₁.party p) N₁.names st t m r k 0) (later : Later r r' k k')
    (a₁ : k'.live 1 = k.live 1 ∧ k'.spent 1 = k.spent 1) (a₂ : r'.message = r.message ∧ r'.challenge 1 = r.challenge 1)
    (o : ∀ p' ≠ p, N'.party p' = N₁.party p') (a : N'.approvals = N₁.approvals) (b : N'.names = N₁.names)
    (d : N'.link = N₁.link) {n' : Note} (np : N'.party p = n') (mv : Moved (N₁.party p) n')
    (sealed : ∀ e ∈ N'.sealed, e ∈ N₁.sealed ∨ Entry N₁.names (st.put (N₁.names.attempt ((N₁.party p).id t)) r' k' []) e)
    (more : Log) (new : Logged c K (Marked p A S N₀ st₀ N')
      { st.put (N₁.names.attempt ((N₁.party p).id t)) r' k' more with log := more }) :
    Since c K p A msg S N₀ st₀ N' (st.put (N₁.names.attempt ((N₁.party p).id t)) r' k' more) :=
  sn.put (i := 0) l P.find ⟨m, List.mem_of_getElem? P.note, P.nonce⟩ P.roles.2.2.2 P.roles.2.2.1 later a₁
    ⟨by rw [a₂.1], a₂.2, fun x => by cases x⟩ (fun _ x => .inl (a₂.1 ▸ x)) (fun p' x => ⟨o p' x, by rw [a]⟩) ⟨b, d⟩ (np ▸ mv.1)
    (fun t x => .inl (mv.2.1 t (np ▸ x))) sealed (np ▸ mv.2.2) more new
omit honest in
theorem going_of {A} {z z' : Session} {N' : Notes} {st' : MState} (sn : Since c K p A z.msg S N₀ st₀ N' st')
    (s : Sound p (N'.party p) N'.names st') {steps} (h : (N'.party p).session = some { z' with steps := steps })
    (e : z'.msg = z.msg ∧ z'.roles = z.roles ∧ z'.width = z.width) : Going S N₀ st₀ (c := c) (K := K) (p := p) A z N' st' :=
  ⟨sn, s, _, h, e⟩

omit honest in
theorem told_close {rest msg} {r : ARec} {k} (h : r.closed = true) : Told "close" rest msg r k :=
  ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h,
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
omit honest in
theorem told_three {y msg m} {r : ARec} {k : NRec} (a : r.message 0 = some msg) (b : k.spent 0 = true) (d : r.sent3 = some m)
    (l : y.length = 4736) : Told "3" (y ++ body3 m) msg r k :=
  ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨a, b, m, d, y, l, rfl⟩,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
omit honest in
theorem step3_opened {T L log msg x ch hi y} (h : step3 T L log msg x = .ok (some (ch, hi), y)) :
    x.length = 3904 ∧ L.Sealed "2" log x ∧ y.length = 8155 := by
  unfold step3 at h
  dsimp only at h
  split_ifs at h with a b d e g
  · cases h; exact ⟨by simpa using a, b, by simp⟩
  · cases h

omit honest in
theorem open_flag (pos t log x) (h : Host) (N : Notes) (s : MState)
    (y : (N.party p).spent t = false ∧ x.length = 3904 ∧ (N.linkAt mac p t).Sealed "2" log x) :
    sem h (openItem mac c p pos t log x) N s =
      sem h (openItem mac c p pos t log x) (N.flag c p t "2" (log ++ x.take 3872)) s := by
  unfold openItem
  rw [sem_bind_ok _ _ _ (sem_me ..), sem_bind_ok _ _ _ (sem_me ..)]
  dsimp only
  rw [if_neg (show ¬ (N.party p).spent t = true by simp [y.1]), flag_party, if_neg (show ¬ (N.party p).spent t = true by simp [y.1])]
  exact sem_receive_flag h N s mac c p t "2" 3904 log x _ y.2.1 y.2.2

variable {A : Prop} {z : Session} (hA : z.width ≠ 0 → A) (s₀ : Sound p (N₀.party p) N₀.names st₀)
include s₀ hA in
theorem both_open (pos t log x) : Both c K (openItem mac c p pos t log x)
    (Pulled S N₀ st₀ (c := c) (K := K) (p := p) A z pos (.started t log)) (After S N₀ st₀ (c := c) (K := K) (p := p) A z) := by
  refine Both.split (fun N => (N.party p).spent t = true) (Both.of_eq ?_) ?_
  · rintro _ s₁ s₂ l ⟨⟨N₁, rfl, hs, sn, -, z', hz, -⟩, sp⟩
    refine ⟨_, _, openItem_spent sp, openItem_spent sp, rfl, l,
      fun _ => ⟨?_, fun _ y => by cases y⟩⟩
    exact since_quiet S N₀ st₀ sn s₀ (.inl rfl) (fun p' d => by simp [upd_party_ne, d]) rfl rfl rfl rfl (by simp; rfl)
      (moved_mark hz (by simpa [Note.steps, hz] using hs) (sn.links.shaped p z' hz) t (f := NonceNote.dropped)
        fun _ => ⟨rfl, fun _ => rfl⟩)
  refine Both.flagged (forged_plain.openItem mac c p _ _ _ _)
    (fun N => (N.party p).spent t = false ∧ x.length = 3904 ∧ (N.linkAt mac p t).Sealed "2" log x)
    (fun N => N.flag c p t "2" (log ++ x.take 3872)) (open_flag mac pos t log x) (Both.of_eq fun N s₁ s₂ l i => ?_)
  obtain ⟨⟨⟨N₁, rfl, hs, sn, snd, z', hz, e⟩, sp⟩, unf⟩ := i
  rw [Bool.not_eq_true] at sp
  replace unf := fun y => unf ⟨sp, y⟩
  have hu : z'.steps[pos]? = some (.started t log) := by simpa [Note.steps, hz] using hs
  obtain ⟨m, r, k, P, lt, F, w⟩ := first_placed snd hz hu rfl (fun _ _ h => by cases h)
  have old := sn.links.shaped p z' hz
  have shape := old.2 _ (List.mem_of_getElem? hu) t rfl
  have tp : (N₁.taken p pos).party p = (N₁.party p).onSteps (·.set pos .done) := upd_party ..
  have tid : ((N₁.taken p pos).party p).id t = (N₁.party p).id t := by rw [tp]; rfl
  have ids := mem_names_of_find (N₀ := N₁) snd P.find
  have hc := honest_at honest P.roles.2.2.2
  have heard (a : x.length = 3904) (b : ((N₁.taken p pos).linkAt mac p t).Sealed "2" log x) (h : ¬ c.At k.roles 2) :
      (((N₁.party p).id t).1, "2", log ++ x.take 3872) ∈ N₁.sealed :=
    tid ▸ sealed_of_flag (unf ⟨a, b⟩) (by rw [tp]; exact pair_of (n := (N₁.party p).onSteps _) P.roles.1 P.roles.2.1 hc h)
  have E₁ := openItem_eq (mac := mac) (c := c) (pos := pos) (log := log) (x := x) (msg := z'.msg) (N := N₁.taken p pos)
    (Answers.alone (K := K) (st := s₁) (by rw [tid, l.find]; exact P.find) P.roles.2.2.2) F.2.1 (by rw [tid]; exact F.2.2.1)
    F.2.2.2 sp fun _ _ => received_peer 0 _ _
  have E₂ := openItem_eq (mac := mac) (c := c) (pos := pos) (log := log) (x := x) (msg := z'.msg) (N := N₁.taken p pos)
    (⟨by rw [tid]; exact P.find, P.roles.2.2.2, hc, fun _ _ => rfl⟩ : Answers (model c K) c K p _ s₂ t r k 0) F.2.1
    (by rw [tid]; exact F.2.2.1) F.2.2.2 sp fun a b => sn.links.got2 ids old.1 P.find shape x (heard a b)
  have fine := openOut_fine (mac := mac) (c := c) (c' := c) (K := K) (x := x) snd hz hu P
  refine ⟨_, _, E₁, E₂, ?_⟩
  rcases h : step3 (K.at r k) ((N₁.taken p pos).linkAt mac p t) log z'.msg x with e' | ⟨_ | ⟨ch, hi⟩, y⟩ <;>
    simp only [openOut, h, Fine, tid] at fine ⊢
  · refine ⟨trivial, by split; exacts [l.endSession p, l], fun _ => ⟨?_, fun _ x => by cases x⟩⟩
    refine since_quiet S N₀ st₀ sn s₀ (by split <;> simp) (fun p' d => ?_) ?_ ?_ ?_ ?_ ?_
      (moved_mark hz hu old t (f := NonceNote.dropped) fun _ => ⟨rfl, fun _ => rfl⟩) <;> split <;> simp [upd_party_ne, *] <;> rfl
  · have sn' := since_put S N₀ st₀ sn lt P (r' := { r with closed := true }) (k' := k.serve 0 none)
      (N' := (((N₁.taken p pos).flag c p t "2" (log ++ x.take 3872)).seal ((N₁.party p).id t).1 "close" (log ++ x)).upd p (·.free t))
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun _ => id⟩ ⟨by simp [NonceRec.serve], rfl⟩ ⟨rfl, rfl⟩ (fun p' d => by simp [upd_party_ne, d]) (by simp)
      (by simp) (by simp) (by simp; rfl) (moved_mark hz hu old t (f := ({ · with busy := false })) fun _ => ⟨rfl, id⟩)
      (fun e he => ?_) [] fun _ h => by cases h
    · exact ⟨trivial, l.put .., fun _ => ⟨sn', fun _ _ => going_of S N₀ st₀ sn' fine
        (by simp [Note.free, Note.onSteps, Note.inSession, hz]; rfl) e⟩⟩
    · simp only [upd_sealed, seal_sealed, flag_sealed, List.mem_cons] at he
      rcases he with rfl | he
      · obtain ⟨y₁, -, rfl⟩ := shape
        exact .inr ⟨_, z'.msg, _, _, y₁ ++ x, ids, find_put P.find rfl, old.1, List.append_assoc .., told_close rfl⟩
      · exact .inl he
  · obtain ⟨a₁, a₂, a₃⟩ := step3_opened h
    obtain ⟨y₁, l₁, rfl⟩ := shape
    have mv := moved_open (t := t) hz hu old (u' := .opened t (header ((N₁.party p).id t).1 ((N₁.party p).id t).2 z'.msg ++ y₁ ++ x ++ y) hi)
      ⟨rfl, fun t' ht' => by
        obtain rfl : t = t' := Option.some.inj ht'
        exact ⟨y₁ ++ x ++ y, by simp [l₁, a₁, a₃], by simp⟩⟩
    have same : SameR r { r with
        challenge := update r.challenge 0 (some ch), topHeard := some hi
        sent3 := some ((K.at r k).v ch.2.2 0, proverTag r ch.2.2 0) } ∧ SameN k (k.spend 0) :=
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    refine ⟨trivial, l.put .., fun _ => ?_⟩
    refine (fun sn' => ⟨sn', fun _ _ => going_of S N₀ st₀ sn' fine
      (by simp [Note.drop, Note.onSteps, Note.inSession, hz]; rfl) e⟩) ?_
    refine since_put S N₀ st₀ sn lt P ⟨same, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun h => by simp [F.2.2.2] at h, id,
        fun _ => rfl, fun i h => by simp only [NonceRec.spend, update_apply]; split; exacts [rfl, h]⟩
      ⟨rfl, by simp [NonceRec.spend]⟩ ⟨rfl, by simp⟩ (fun p' d => by simp [upd_party_ne, d]) (by simp) (by simp) (by simp)
      (by simp) mv (fun e he => ?_) _ fun e' he => ?_
    · simp only [upd_sealed, seal_sealed, flag_sealed, List.mem_cons] at he
      rcases he with rfl | he
      · exact .inr ⟨_, z'.msg, _, _, y₁ ++ x ++ body3 _, ids, find_put P.find rfl, old.1, by simp only [List.append_assoc]; rfl,
          told_three F.2.1 (by simp [NonceRec.spend]) rfl (by simp [l₁, a₁])⟩
      · exact .inl he
    · have role : c.role k.roles = 2 := by
        by_contra o; simp [o] at he
      simp only [role, if_true] at he
      rcases entry_cases c K (n := k) (r := r) z'.msg with o | ⟨σ, o⟩ <;> rw [o] at he
      · cases he
      obtain rfl := List.mem_singleton.1 he
      refine ⟨_, _, _, find_put (more := []) P.find rfl, fun i hi => ?_, fun σ' h' => ⟨?_, .inr ⟨role, .inr ⟨hA (e.2.2 ▸ w), ?_,
        t, sn.grows.length ▸ lt, by rw [← sn.grows.id, ← sn.names.1], ?_, ?_⟩⟩⟩⟩
      · fin_cases i
        · exact F.2.1
        · obtain ⟨r₁, k₁, f₁, told⟩ := sn.links.told ids old.1 (List.append_assoc .. ▸ heard a₁ a₂ hi)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (P.find.symm.trans f₁))
          exact (told.2.1 rfl).1
      · cases h'; exact (entry_same same.1 same.2 _).trans o
      · obtain ⟨r₀, k₀, f₀, s⟩ := sn.frame.find_back P.find
        exact ⟨(r₀, k₀), f₀, s.1 ▸ P.roles.2.2.2⟩
      · refine (sn.flying t ⟨_, List.mem_of_getElem? hs, rfl⟩).imp id fun x => x.2.grow ?_
        simpa using mv.1
      · have := P.note
        simp only [List.getElem!_eq_getElem?_getD] at this
        simp [Note.spent, Note.drop, Note.mark, Note.onSteps, Note.inSession, this, NonceNote.dropped]

omit honest in
theorem later_serve (r : ARec) (k : NRec) : Later r r k (k.serve 0 none) := .refl ⟨rfl, rfl, rfl⟩ fun _ => id
omit honest in
theorem finish_flag (hi t log x) (h : Host) (N : Notes) (s : MState) (y : Shaped4 x ∧ (N.linkAt mac p t).Sealed "4" log x) :
    sem h (finishItem mac c p t log hi x) N s =
      sem h (finishItem mac c p t log hi x) (N.flag c p t "4" (log ++ x.take (x.length - 32))) s := by
  unfold finishItem
  rcases y.1 with ⟨a, b⟩ | ⟨a, b⟩
  · rw [if_neg (by rw [a]; simp), if_neg (by simp [b]), a]
    exact sem_receive_flag h N s mac c p t "4" 7004 log x _ a y.2
  · rw [if_pos ⟨a, b⟩, a]
    exact sem_receive_flag h N s mac c p t "4" 33 log x _ a y.2
include s₀ in
theorem both_finish (pos t log hi x) : Both c K (finishItem mac c p t log hi x)
    (Pulled S N₀ st₀ (c := c) (K := K) (p := p) A z pos (.opened t log hi)) (After S N₀ st₀ (c := c) (K := K) (p := p) A z) := by
  refine Both.flagged (forged_plain.finishItem mac c p _ _ _ _) (fun N => Shaped4 x ∧ (N.linkAt mac p t).Sealed "4" log x)
    (fun N => N.flag c p t "4" (log ++ x.take (x.length - 32))) (finish_flag mac hi t log x) (Both.of_eq fun N s₁ s₂ l i => ?_)
  obtain ⟨⟨N₁, rfl, hs, sn, snd, z', hz, e⟩, unf⟩ := i
  have hu : z'.steps[pos]? = some (.opened t log hi) := by simpa [Note.steps, hz] using hs
  obtain ⟨m, r, k, P, lt, F, w⟩ := first_placed snd hz hu rfl (fun _ _ h => by cases h)
  obtain ⟨ch, hch⟩ := Option.ne_none_iff_exists'.1 F.2.2.1
  have old := sn.links.shaped p z' hz
  have shape := old.2 _ (List.mem_of_getElem? hu) t rfl
  have tp : (N₁.taken p pos).party p = (N₁.party p).onSteps (·.set pos .done) := upd_party ..
  have tid : ((N₁.taken p pos).party p).id t = (N₁.party p).id t := by rw [tp]; rfl
  have ids := mem_names_of_find (N₀ := N₁) snd P.find
  have hc := honest_at honest P.roles.2.2.2
  have heard (a : Shaped4 x) (b : ((N₁.taken p pos).linkAt mac p t).Sealed "4" log x) (h : ¬ c.At k.roles 2) :
      (((N₁.party p).id t).1, "4", log ++ x.take (x.length - 32)) ∈ N₁.sealed :=
    tid ▸ sealed_of_flag (unf ⟨a, b⟩) (by rw [tp]; exact pair_of (n := (N₁.party p).onSteps _) P.roles.1 P.roles.2.1 hc h)
  have E₁ := finishItem_eq (mac := mac) (c := c) (log := log) (x := x) (msg := z'.msg) (N := N₁.taken p pos)
    (Answers.alone (K := K) (st := s₁) (by rw [tid, l.find]; exact P.find) P.roles.2.2.2) F.2.1 hch F.2.2.2.1
    (by rw [tid]; exact F.2.2.2.2.1) F.2.2.2.2.2 (fun _ _ _ => received_peer 0 _ _) fun _ _ _ _ _ => received_peer 0 _ _
  have E₂ := finishItem_eq (mac := mac) (c := c) (log := log) (x := x) (msg := z'.msg) (N := N₁.taken p pos)
    (⟨by rw [tid]; exact P.find, P.roles.2.2.2, hc, fun _ _ => rfl⟩ : Answers (model c K) c K p _ s₂ t r k 0) F.2.1 hch F.2.2.2.1
    (by rw [tid]; exact F.2.2.2.2.1) F.2.2.2.2.2
    (fun a b d => sn.links.gotReject ids old.1 P.find shape x a fun h => by simpa only [a] using heard (.inr ⟨a, b⟩) d h)
    fun m' a b d g => sn.links.gotRelease ids old.1 P.find shape hi x m' a
      (fun h => by simpa only [a] using heard (.inl ⟨a, b⟩) d h) g
  have fine := finishOut_fine (mac := mac) (c := c) (K := K) (x := x) (msg := z'.msg) (ch := ch) snd hz hu P
  refine ⟨_, _, E₁, E₂, ?_⟩
  rcases h : step5 (K.at r k) ((N₁.taken p pos).linkAt mac p t) log z'.msg ch hi x with e' | o <;>
    simp only [finishOut, h, Fine, tid] at fine ⊢
  · refine ⟨trivial, by split; exacts [l.endSession p, l], fun _ => ⟨?_, fun _ x => by cases x⟩⟩
    refine since_quiet S N₀ st₀ sn s₀ (by split <;> simp) (fun p' d => ?_) ?_ ?_ ?_ ?_ ?_
      (moved_mark hz hu old t (f := NonceNote.dropped) fun _ => ⟨rfl, fun _ => rfl⟩) <;> split <;> simp [upd_party_ne, *] <;> rfl
  · refine ⟨trivial, l.put .., fun _ => ?_⟩
    refine (fun sn' => ⟨sn', fun _ _ => going_of S N₀ st₀ sn' fine (by simp [Note.onSteps, Note.inSession, hz]; rfl) e⟩) ?_
    exact since_put S N₀ st₀ sn lt P (later_serve r k) ⟨by simp [NonceRec.serve], rfl⟩ ⟨rfl, rfl⟩
      (fun p' d => by simp [upd_party_ne, d]) (by simp) (by simp) (by simp) (by simp) (moved_taken hz hu old)
      (fun e he => .inl (by simpa using he)) [] fun _ h => by cases h
include s₀ in
theorem both_skipped (pos t log hi x) :
    Both c K (do receive mac c p t "skip" 32 log x; let _ ← ask (.step5 (← index p t) none))
    (Pulled S N₀ st₀ (c := c) (K := K) (p := p) A z pos (.opened t log hi)) (After S N₀ st₀ (c := c) (K := K) (p := p) A z) := by
  refine Both.flagged ((forged_plain.receive mac c p _ _ _ _ _).bind fun _ => (Keeps.index p t).bind fun _ =>
      (Keeps.ask rfl).bind fun _ => .pure _) (fun N => x = (N.linkAt mac p t).tag "skip" log)
    (fun N => N.flag c p t "skip" log) (fun h N s y => ?_) (Both.of_eq fun N s₁ s₂ l i => ?_)
  · have a : x.length = 32 := by rw [y]; simp
    simpa only [Nat.sub_self, List.take_zero, List.append_nil] using sem_receive_flag h N s mac c p t "skip" 32 log x _ a
      (by rw [Link.Sealed, a]; simpa [Link.seal] using y)
  obtain ⟨⟨N₁, rfl, hs, sn, snd, z', hz, e⟩, unf⟩ := i
  have hu : z'.steps[pos]? = some (.opened t log hi) := by simpa [Note.steps, hz] using hs
  obtain ⟨m, r, k, P, lt, F, w⟩ := first_placed snd hz hu rfl (fun _ _ h => by cases h)
  obtain ⟨ch, hch⟩ := Option.ne_none_iff_exists'.1 F.2.2.1
  have old := sn.links.shaped p z' hz
  have shape := old.2 _ (List.mem_of_getElem? hu) t rfl
  have tp : (N₁.taken p pos).party p = (N₁.party p).onSteps (·.set pos .done) := upd_party ..
  have tid : ((N₁.taken p pos).party p).id t = (N₁.party p).id t := by rw [tp]; rfl
  have ids := mem_names_of_find (N₀ := N₁) snd P.find
  have hc := honest_at honest P.roles.2.2.2
  have heard (b : x = ((N₁.taken p pos).linkAt mac p t).tag "skip" log) (h : ¬ c.At k.roles 2) :
      (((N₁.party p).id t).1, "skip", log) ∈ N₁.sealed :=
    tid ▸ sealed_of_flag (unf b) (by rw [tp]; exact pair_of (n := (N₁.party p).onSteps _) P.roles.1 P.roles.2.1 hc h)
  have E₁ := skipped_eq (mac := mac) (c := c) (log := log) (x := x) (N := N₁.taken p pos)
    (Answers.alone (K := K) (st := s₁) (by rw [tid, l.find]; exact P.find) P.roles.2.2.2) F.2.1 hch F.2.2.2.1
    (by rw [tid]; exact F.2.2.2.2.1) F.2.2.2.2.2 fun _ => received_peer 0 _ _
  have E₂ := skipped_eq (mac := mac) (c := c) (log := log) (x := x) (N := N₁.taken p pos)
    (⟨by rw [tid]; exact P.find, P.roles.2.2.2, hc, fun _ _ => rfl⟩ : Answers (model c K) c K p _ s₂ t r k 0) F.2.1 hch F.2.2.2.1
    (by rw [tid]; exact F.2.2.2.2.1) F.2.2.2.2.2 fun a => sn.links.gotSkip ids old.1 P.find shape (heard a)
  have fine := skippedOut_fine (mac := mac) (c := c) (x := x) snd hz hu P
  refine ⟨_, _, E₁, E₂, ?_⟩
  rcases h : notice ((N₁.taken p pos).linkAt mac p t) "skip" log x with e' | o <;>
    simp only [skippedOut, h, Fine, tid] at fine ⊢
  · refine ⟨trivial, l, fun _ => ⟨?_, fun _ x => by cases x⟩⟩
    exact since_quiet S N₀ st₀ sn s₀ (.inl rfl) (fun p' d => by simp [upd_party_ne, d]) rfl rfl rfl rfl (by simp; rfl)
      (moved_mark hz hu old t (f := NonceNote.dropped) fun _ => ⟨rfl, fun _ => rfl⟩)
  · refine ⟨trivial, l.put .., fun _ => ?_⟩
    refine (fun sn' => ⟨sn', fun _ _ => going_of S N₀ st₀ sn' fine (by simp [Note.onSteps, Note.inSession, hz]; rfl) e⟩) ?_
    exact since_put S N₀ st₀ sn lt P (later_serve r k) ⟨by simp [NonceRec.serve], rfl⟩ ⟨rfl, rfl⟩
      (fun p' d => by simp [upd_party_ne, d]) (by simp) (by simp) (by simp) (by simp) (moved_taken hz hu old)
      (fun e he => .inl (by simpa using he)) [] fun _ h => by cases h

include s₀ hA in
theorem both_signingItem (i : Item) : Both c K (signingItem mac c p i)
    (Going S N₀ st₀ (c := c) (K := K) (p := p) A z) (After S N₀ st₀ (c := c) (K := K) (p := p) A z) := by
  have F := forged_plain
  have fail {α β : Type} {e : Except Abort α} {a : Abort} {N s} (x : After S N₀ st₀ (c := c) (K := K) (p := p) A z e N s) :
      After S N₀ st₀ (c := c) (K := K) (p := p) A z (.error a : Except Abort β) N s := ⟨x.1, fun _ y => by cases y⟩
  have good {α β : Type} {a : α} {b : β} {N s} (x : After S N₀ st₀ (c := c) (K := K) (p := p) A z (.ok a) N s) :
      After S N₀ st₀ (c := c) (K := K) (p := p) A z (.ok b) N s := ⟨x.1, fun _ _ => x.2 a rfl⟩
  have wrong (u : Stage) : Both c K (dropStage p u >>= fun _ => (throw .Order : Run (List Bytes × Bool × Option Bytes)))
      (Pulled S N₀ st₀ (c := c) (K := K) (p := p) A z i.pos u) (After S N₀ st₀ (c := c) (K := K) (p := p) A z) := by
    refine Both.bind (Q := fun _ N s => Since c K p A z.msg S N₀ st₀ N s)
      (Both.notes (fun N => (.ok (), N.upd p (·.dropStage u))) (fun h N s => sem_dropStage h N s p u) ?_)
      (fun _ => Both.throw _ fun _ _ x => ⟨x, fun _ y => by cases y⟩) (fun _ _ _ x => ⟨x, fun _ y => by cases y⟩)
      fun _ => Keeps.throw _
    rintro _ s ⟨N₁, rfl, hs, sn, -, z', hz, -⟩
    exact since_quiet S N₀ st₀ sn s₀ (.inl rfl) (fun p' d => by simp [upd_party_ne, d]) rfl rfl rfl rfl (by simp)
      (moved_dropStage (pos := i.pos) (u := u) hz (by simpa [Note.steps, hz] using hs) (sn.links.shaped p z' hz) u)
  unfold signingItem
  refine Both.bind (Q := fun e N s => match e with
      | .ok u => Pulled S N₀ st₀ (c := c) (K := K) (p := p) A z i.pos u N s
      | .error _ => Since c K p A z.msg S N₀ st₀ N s)
    (Both.notes _ (fun h N s => sem_takeStep h N s p i.pos) fun N s g => ?_) (fun u => ?_)
    (fun _ _ _ x => ⟨x, fun _ y => by cases y⟩) fun u => ?_
  · cases o : (N.party p).steps[i.pos]? with
    | none => exact g.1
    | some u => exact ⟨N, rfl, o, g⟩
  · split
    · exact (both_open S N₀ st₀ mac honest hA s₀ _ _ _ _).bind (fun _ => Both.pure _ fun _ _ => good) (fun _ _ _ => fail)
        fun _ => Keeps.pure _
    · refine (both_finish S N₀ st₀ mac honest s₀ _ _ _ _ _).bind (fun o => ?_) (fun _ _ _ => fail) fun o => ?_ <;> cases o
      exacts [Both.throw _ fun _ _ => fail, Both.pure _ fun _ _ => good, Keeps.throw _, Keeps.pure _]
    · refine (both_finish S N₀ st₀ mac honest s₀ _ _ _ _ _).bind (fun o => ?_) (fun _ _ _ => fail) fun o => ?_ <;> cases o
      exacts [Both.pure _ fun _ _ => good, Both.throw _ fun _ _ => fail, Keeps.pure _, Keeps.throw _]
    · rename_i t log hi _
      have := (both_skipped S N₀ st₀ mac honest (K := K) (A := A) (z := z) s₀ i.pos t log hi i.body).bind
        (f := fun _ => pure (([], false, none) : List Bytes × Bool × Option Bytes))
        (R := After S N₀ st₀ (c := c) (K := K) (p := p) A z) (fun _ => Both.pure _ fun _ _ => good) (fun _ _ _ => fail)
        fun _ => Keeps.pure _
      simpa only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind] using this
    · exact wrong _
  · split
    · exact (F.openItem mac c p _ _ _ _).bind fun _ => .pure _
    · refine (F.finishItem mac c p _ _ _ _).bind fun o => ?_
      cases o
      exacts [.throw _, .pure _]
    · refine (F.finishItem mac c p _ _ _ _).bind fun o => ?_
      cases o
      exacts [.pure _, .throw _]
    · exact (F.receive mac c p _ _ _ _ _).bind fun _ => (Keeps.index p _).bind fun _ => (Keeps.ask rfl).bind fun _ => .pure _
    · exact (F.dropStage p _).bind fun _ => .throw _
include s₀ hA in
theorem both_signingFrame (reply) : Both c K (signingFrame mac c p z reply)
    (fun N st => Going S N₀ st₀ (c := c) (K := K) (p := p) A z N st ∧ Still p N₀ N) fun e N st =>
      Since c K p A z.msg S N₀ st₀ N st ∧ (∀ y ∈ (N.party p).session, y.msg = z.msg ∧ y.width = z.width) ∧
      ∀ t, Taken (N₀.party p) (N.party p) t → e.toBool = true ∧ Flying (N.party p) t := by
  have F := forged_plain
  let Q (e : Except Abort (Bool × Bytes)) (N : Notes) (st : MState) : Prop := Since c K p A z.msg S N₀ st₀ N st ∧
    match e with
    | .ok _ => Lifted p N₀ N ∧ ∀ y ∈ (N.party p).session, y.msg = z.msg ∧ y.width = z.width
    | .error _ => Still p N₀ N
  have stop {a N s} (g : Going S N₀ st₀ (c := c) (K := K) (p := p) A z N s ∧ Still p N₀ N) : Q (.error a) N s := ⟨g.1.1, g.2⟩
  have last (d l : List Bytes) : Both c K (if d ++ l = [] then throw Abort.Used >>= fun _ : PUnit => pure (false, frame 0 (d ++ l))
      else pure (false, frame 0 (d ++ l)) : Run (Bool × Bytes))
      (fun N s => Going S N₀ st₀ (c := c) (K := K) (p := p) A z N s ∧ Lifted p N₀ N ∧ (l = [] → Still p N₀ N)) Q :=
    Both.ite _ (fun o => Both.throw _ fun _ _ g => ⟨g.1.1, g.2.2 (List.append_eq_nil_iff.1 o).2⟩) fun _ =>
      Both.pure _ fun N s g => ⟨g.1.1, g.2.1, fun y hy => by
        obtain ⟨⟨-, -, z', h', e⟩, -⟩ := g
        obtain rfl : z' = y := Option.some.inj (h'.symm.trans hy)
        exact ⟨e.1, e.2.2⟩⟩
  have keepLast (l : List Bytes) : Keeps false (fun N _ => N.forged = true) (fun N _ => N.forged = true)
      (if l = [] then throw Abort.Used >>= fun _ : PUnit => pure (false, frame 0 l) else pure (false, frame 0 l) :
        Run (Bool × Bytes)) := by
    split_ifs
    exacts [Keeps.throw_bind _ _, .pure _]
  refine Both.tryCatch (Q := Q) ?_ (fun a => ?_) (fun a N s x => ⟨x.1, x.2.2, fun t y => ⟨rfl, x.2.1 t y⟩⟩)
    fun _ => (F.endSession p).bind fun _ => .throw _
  swap
  · refine ((both_end S N₀ st₀ (A := A) (msg := z.msg) s₀ (P := fun N _ => Still p N₀ N)).mono (fun _ _ x => x)
      fun _ _ _ x => x).bind (fun _ => Both.throw _ ?_) (fun _ _ _ x => by cases x.1) fun _ => .throw _
    rintro _ _ ⟨-, sn, N₁, _, g, rfl, -⟩
    exact ⟨sn, fun y hy => by simp at hy, fun t y => (Still.not_taken (by simpa [Still] using g) t y).elim⟩
  split
  swap
  · exact Both.throw _ fun N s i => stop (a := .Malformed) i
  rename_i items _
  dsimp only
  refine Both.ite _ (fun _ => Both.throw _ fun N s i => stop (a := .Order) i) fun _ => ?_
  have items' := Both.mapM (c := c) (K := K) (f := signingItem mac c p) items
    (fun _ _ => Going S N₀ st₀ (c := c) (K := K) (p := p) A z) (After S N₀ st₀ (c := c) (K := K) (p := p) A z)
    (fun a _ _ => (both_signingItem S N₀ st₀ mac honest hA s₀ a).mono (fun _ _ => id) fun e _ _ x => by
      cases e with
      | ok b => exact x.2 b rfl
      | error _ => exact ⟨x.1, fun _ y => by cases y⟩) (fun _ _ _ g => ⟨g.1, fun _ _ => g⟩) (F.signingItem mac c p) []
  simp only [List.nil_append, bind_pure] at items'
  refine (items'.keeping (I := Still p N₀) (Keeps.mapM _ ((still_plain p N₀ (0, 0)).signingItem mac c p))).bind (fun done => ?_)
    (fun _ _ _ x => ⟨x.1.1, x.2⟩) fun done => ?_
  · split
    · refine ((both_end S N₀ st₀ (A := A) (msg := z.msg) s₀ (P := fun N _ => Still p N₀ N)).mono (fun _ _ x => ⟨x.1.1, x.2⟩)
        fun _ _ _ x => x).bind (fun _ => Both.pure _ ?_) (fun _ _ _ x => by cases x.1) fun _ => .pure _
      rintro _ _ ⟨-, sn, N₁, _, g, rfl, -⟩
      exact ⟨sn, fun t y => (Still.not_taken (by simpa [Still] using g) t y).elim, fun y hy => by simp at hy⟩
    · refine Both.ite _ (fun _ => (last _ []).mono
        (fun _ _ x => ⟨x.1.2 _ rfl, fun t y => (x.2.not_taken t y).elim, fun _ => x.2⟩) fun _ _ _ x => x) fun _ => ?_
      exact ((both_startSet S N₀ st₀ mac honest z hA).mono (fun _ _ x => ⟨x.1.2 _ rfl, x.2⟩) fun _ _ _ x => x).bind
        (fun _ => last _ _) (fun _ _ _ x => x.elim) fun _ => keepLast _
  · split
    · exact (F.endSession p).bind fun _ => .pure _
    · split_ifs
      exacts [keepLast _, (F.startSet mac p forged_pays).bind fun _ => keepLast _]
theorem both_signing (reply) : Both c K (signing mac c p reply) (Start S N₀ st₀ (c := c) (K := K) (p := p)) fun e N st =>
    ∃ N₁, Since c K p (∃ z ∈ (N₀.party p).session, z.width ≠ 0) ((N₀.party p).session.elim [] (·.msg)) S N₀ st₀ N₁ st ∧
      Forgot p N₁ N ∧ (∀ t, Taken (N₀.party p) (N₁.party p) t → e.toBool = true ∧ N = N₁ ∧ Flying (N.party p) t) ∧
      ∀ z ∈ (N.party p).session, ∃ z₀ ∈ (N₀.party p).session, z.msg = z₀.msg ∧ z.width = z₀.width := by
  refine Both.start fun s₀ L₀ => ?_
  rw [signing_frame]
  refine Both.readMe fun n => Both.assume (n = N₀.party p) (by rintro _ _ ⟨rfl, rfl, -⟩; rfl) ?_
  rintro rfl
  split
  swap
  · refine Both.throw _ ?_
    rintro _ _ ⟨-, rfl, rfl⟩
    exact ⟨_, Since.start p _ _ S L₀, .inl rfl, fun t x => (Still.not_taken rfl t x).elim, fun z hz => ⟨z, hz, rfl, rfl⟩⟩
  rename_i z hz
  rw [hz]
  generalize hA' : (∃ y ∈ some z, y.width ≠ 0) = A
  have hA : z.width ≠ 0 → A := fun w => hA' ▸ ⟨z, rfl, w⟩
  refine (both_signingFrame S N₀ st₀ mac honest hA s₀ reply).thenForget.mono ?_ ?_
  · rintro _ _ ⟨-, rfl, rfl⟩
    exact ⟨⟨Since.start p _ _ S L₀, s₀, z, hz, rfl, rfl, rfl⟩, rfl⟩
  · rintro e N st ⟨N₁, f, a, b, d⟩
    have g : Forgot p N₁ N := .inr f
    refine ⟨N₁, a, g, fun t x => ?_, fun y hy => ⟨z, rfl, b y (g.session ▸ hy)⟩⟩
    obtain ⟨d₁, u, hu, d₂⟩ := d t x
    cases o : (N₁.party p).session with
    | none => simp [Note.steps, o] at hu
    | some y => obtain rfl := g.eq o; exact ⟨d₁, rfl, u, hu, d₂⟩

end Refine.Nunatak.Code
